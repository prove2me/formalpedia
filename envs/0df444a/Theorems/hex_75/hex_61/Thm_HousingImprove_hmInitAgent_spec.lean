-- Prove2me | Theorems.hex_75.hex_61.Thm_HousingImprove_hmInitAgent_spec
-- name    : HousingImprove.hmInitAgent_spec
-- status  : Proved
-- author  : @fl-39
-- created : 2026-12-14T18:13:28.133813+00:00
-- url     : https://prove2.me/theorems/75610c94-f691-5e45-a57a-f92c42089639
-- title:
--   Specification and per-agent linear-time bound of `hmInitAgent`
-- statement:
--   For each agent $a \in \mathrm{Fin}\, n$ in a housing market $H$ (presented by $I$) with $p$-improvement $H'$ (presented by $I'$) and core allocation $X$ of $H$, `hmInitAgent` decides whether $a \in Q = \{a \neq p : X(a) \prec'_a p\}$, sets `rootN[a]` and `vroot[a]` to the root of $a$'s envy region in $\tilde{H}$, marks the strict upper set `inReg` of that root in $H_a$, computes in-degrees `cnt` from `{root} \cup \text{region}`, appends the region nodes of $a$ to the house in-lists `inL`, leaves all other agents' entries and `Y`, `Yin`, `R`, `inP`, `active`, `blocked` untouched, and takes at most $60(|A(a)| + \sum_{b \in A(a)} |\mathrm{up}_a(b)|)$ unit operations.
-- source:
--   Schlotter, Biró, Fleiner, The core of housing markets from an agent's perspective: Is it worth sprucing up your home?, arXiv:2110.06875v3, §4.1 and Lemma 4, pp.12, 18

import Mathlib
import Definitions.hex_de.hex_83.Def_HousingImprove_IsPImprovement
import Definitions.hex_da.hex_b0.Def_HousingImprove_Step
import Definitions.hex_e2.hex_b3.Def_HousingImprove_hmImproveProg

namespace HousingImprove

theorem hmInitAgent_spec :
    ∀ (n : ℕ) (H H' : Market (Fin n)) (I I' : HassePres n) (p : Fin n)
      (X : Equiv.Perm (Fin n)) (fuel : ℕ)
      (pos mem mark : Array ℕ) (vis : Array Bool) (S : HMSt) (a : Fin n) (c : ℕ),
      Represents I H → Represents I' H' → H.IsCore X → IsPImprovement p H H' →
      let F := ((preprocess I).run 0).1
      F.M < fuel →
      pos.size = n → mem.size = n → mark.size = n → vis.size = F.M →
      S.inQ.size = n → S.rootN.size = n → S.vroot.size = n →
      S.inReg.size = F.M → S.cnt.size = F.M → S.inL.size = n →
      (∀ b < n, mem.getD b 0 ≤ a.val) →
      (∀ b < n, mark.getD b 0 ≤ a.val) →
      (∀ v < F.M, F.own.getD v 0 = a.val → vis.getD v false = false) →
      (∀ v < F.M, F.own.getD v 0 = a.val → S.inReg.getD v false = false) →
      (∀ v < F.M, F.own.getD v 0 = a.val → S.cnt.getD v 0 = 0) →
      let res := (hmInitAgent I I' X p F fuel pos mem mark vis S a).run c
      let pos' := res.1.1
      let mem' := res.1.2.1
      let mark' := res.1.2.2.1
      let vis' := res.1.2.2.2.1
      let S' := res.1.2.2.2.2
      let m_a := (I.verts a).length
      let e_a := ((I.verts a).map fun b => (I.up a b).length).sum
      let useP : Prop := a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)
      res.2 ≤ c + 60 * (m_a + e_a) ∧
      pos'.size = n ∧ mem'.size = n ∧ mark'.size = n ∧ vis'.size = F.M ∧
      S'.inQ.size = n ∧ S'.rootN.size = n ∧ S'.vroot.size = n ∧
      S'.inReg.size = F.M ∧ S'.cnt.size = F.M ∧ S'.inL.size = n ∧
      S'.Y = S.Y ∧ S'.Yin = S.Yin ∧ S'.R = S.R ∧ S'.inP = S.inP ∧
      S'.active = S.active ∧ S'.blocked = S.blocked ∧
      (∀ b < n, mem'.getD b 0 ≤ a.val + 1) ∧
      (∀ b < n, mark'.getD b 0 ≤ a.val + 1) ∧
      (∀ v < F.M, F.own.getD v 0 ≠ a.val →
        vis'.getD v false = vis.getD v false ∧
        S'.inReg.getD v false = S.inReg.getD v false ∧
        S'.cnt.getD v 0 = S.cnt.getD v 0) ∧
      (∀ b < n, b ≠ a.val →
        S'.inQ.getD b false = S.inQ.getD b false ∧
        S'.rootN.getD b none = S.rootN.getD b none ∧
        S'.vroot.getD b #[] = S.vroot.getD b #[]) ∧
      (S'.inQ.getD a.val false = true ↔ a ∈ Qset H' X p) ∧
      (useP → S'.rootN.getD a.val none = none ∧ (S'.vroot.getD a.val #[]).toList.Nodup ∧
        ∀ v, v ∈ (S'.vroot.getD a.val #[]).toList ↔
          ∃ hv : v < F.M, F.own.getD v 0 = a.val ∧
            ∃ hg : F.gid.getD v 0 < n, ⟨F.gid.getD v 0, hg⟩ ∈ I'.up a p) ∧
      (¬ useP → ∃ x0 < F.M, S'.rootN.getD a.val none = some x0 ∧
        F.own.getD x0 0 = a.val ∧ F.gid.getD x0 0 = (X a).val ∧
        S'.vroot.getD a.val #[] = #[]) ∧
      (∀ v < F.M, F.own.getD v 0 = a.val →
        ∀ b : Fin n, F.gid.getD v 0 = b.val →
          (S'.inReg.getD v false = true ↔ (useP ∧ H'.lt a p b) ∨ (¬ useP ∧ H'.lt a (X a) b))) ∧
      (∀ v < F.M, F.own.getD v 0 = a.val → S'.inReg.getD v false = true →
        let outs0 := match S'.rootN.getD a.val none with
          | none => S'.vroot.getD a.val #[]
          | some x0 => F.upF.getD x0 #[]
        S'.cnt.getD v 0 =
          (if v ∈ outs0.toList then 1 else 0) +
          ((F.dnF.getD v #[]).toList.filter (fun u => S'.inReg.getD u false)).length) ∧
      (∀ u < n, ∃ added : List ℕ,
        (S'.inL.getD u #[]).toList = (S.inL.getD u #[]).toList ++ added ∧
        added.Nodup ∧
        ∀ v, v ∈ added ↔
          v < F.M ∧ F.own.getD v 0 = a.val ∧ F.gid.getD v 0 = u ∧ S'.inReg.getD v false = true) := by
  sorry

end HousingImprove
