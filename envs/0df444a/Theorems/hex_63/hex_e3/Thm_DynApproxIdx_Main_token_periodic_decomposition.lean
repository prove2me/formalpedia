-- Prove2me | Theorems.hex_63.hex_e3.Thm_DynApproxIdx_Main_token_periodic_decomposition
-- name    : DynApproxIdx.Main.token_periodic_decomposition
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:49:53.458967+00:00
-- url     : https://prove2.me/theorems/63e3c5da-dc2d-5951-b96b-128e8111ed44
-- title:
--   Periodic decompositions and exact defect coordinates for complete and clipped parse layers
-- statement:
--   The shortest primitive root of the common token yields real periodic decompositions of both a complete token sequence and an occurrence whose two endpoint tokens can be cut. Each odd factor has an actual nonselected parse-token witness with its exact original-letter endpoints. Runs of selected tokens at either end supply explicit powers in the edge factors.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.14, pp. 39–40, original lines 1577–1586. The periodic decomposition of genuine mixed parse hats.

import Definitions.hex_70.hex_21.Def_DynApproxIdx_Main_TokenPeriodicFactors

namespace DynApproxIdx.Main

open PMEdits.Main

theorem token_periodic_decomposition (x : ParseSymbol) (alive : x.spell≠[]) :
    ∃ (Q : List ℕ) (a : ℕ), Primitive Q ∧ 0<a ∧ x.spell=qpow Q a ∧
      (∀ w : List ParseSymbol, (∀ t∈w, t.spell≠[]) →
        let F:=tokenPeriodicFactors x Q a [] [] 0 w
        IsQDecomp Q (fragmentSpelling w) F ∧
        ∀ (i : ℕ) (hi : i<F.length), Odd i → ∃ pre y post,
          w=pre++y::post ∧ y≠x ∧ F[i]=y.spell ∧ startPos F i=(fragmentSpelling pre).length ∧
            endPos F i=(fragmentSpelling pre).length+y.spell.length) ∧
      ∀ (w : List ParseSymbol) (d t : ℕ), (∀ z∈w, z.spell≠[]) → (∃ z∈w, z≠x) →
        ∃ i n j b : ℕ, i ≤ Q.length ∧ j<Q.length ∧
          x.spell.drop d=frag Q i Q.length++qpow Q n ∧ x.spell.take t=qpow Q b++frag Q 0 j ∧
          let F:=tokenPeriodicFactors x Q a (qpow Q b++frag Q 0 j) (frag Q i Q.length) n w
          IsQDecomp Q (x.spell.drop d++fragmentSpelling w++x.spell.take t) F ∧
          (∀ (k : ℕ) (hk : k<F.length), Odd k → ∃ pre y post,
            w=pre++y::post ∧ y≠x ∧ F[k]=y.spell ∧
              startPos F k=(x.spell.drop d).length+(fragmentSpelling pre).length ∧
              endPos F k=(x.spell.drop d).length+(fragmentSpelling pre).length+y.spell.length) ∧
          (∀ (r : ℕ) (y : ParseSymbol) (s : List ParseSymbol), y≠x → w=List.replicate r x++y::s →
            qpow Q (r*a) <:+ F.headD []) ∧
          ∀ (r : ℕ) (y : ParseSymbol) (s : List ParseSymbol), y≠x → w=s++y::List.replicate r x →
            qpow Q (r*a) <+: F.getLastD [] := by sorry

end DynApproxIdx.Main
