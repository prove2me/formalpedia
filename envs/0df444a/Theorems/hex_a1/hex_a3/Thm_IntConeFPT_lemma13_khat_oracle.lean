-- Prove2me | Theorems.hex_a1.hex_a3.Thm_IntConeFPT_lemma13_khat_oracle
-- name    : IntConeFPT.lemma13_khat_oracle
-- status  : Proved
-- author  : @ohnesorgefelix
-- created : 2026-12-01T12:20:31.826153+00:00
-- url     : https://prove2.me/theorems/a1a31477-1d52-59bf-a26f-2ad6e4571271
-- title:
--   Lemma 13, problem side: box bound, strict separation oracle for the projected region and lifting machines
-- statement:
--   For valid instances $I$ there are a constant $C$, machines Pre, Psep, Plift and a number $M_b$ (with $1\le M_b$ and $|\mathrm{enc}(M_b)|\le|I|^C$) such that for every $N_{\max}$, candidate tuple $R$ and budget $\gamma\in\mathbb Q$, with $\rho=\max(1,N_{\max}M_b)$ and the $n=\sum_t|R^{(t)}|(d+1)$ integer variables $(z,n)$ of $\hat K_R(\gamma)$ laid out as an explicit vector in $\mathbb Z^n$:
--   (i) every point of $\hat K_R(\gamma)$ lies in the box $0\le n_r^{(t)}\le\rho$, $|z_{r,j}^{(t)}|\le\rho$;
--   (ii) Pre maps the Lemma 13 input word to a framed context word carrying $(n,\rho)$ in time $(|\mathrm{inp}|+2)^C$;
--   (iii) there is a strict separation oracle at integer points: it either certifies $y\in\hat K_R(\gamma)$ or returns a rational $c$ with $c\cdot x<c\cdot y$ for all $x\in\hat K_R(\gamma)$, with all cut entries of height at most $2^S$, $S=(|\mathrm{inp}|+n(\mathrm{size}(\rho)+2)+2)^C$; Psep computes it on framed query words in time $2^{Cd^3}(|w|+2)^C$;
--   (iv) Plift outputs the encoding of "none", and for every integer point $y\in\hat K_R(\gamma)$ it outputs a lift $(z,w,n)\in K_R(\gamma)$ with the same $z,n$, in time $2^{Cd^3}(|w|+2)^C$.
--   Together with a generic integer-feasibility oracle machine this yields Lemma 13.
-- source:
--   Jansen–Ohnesorge–Schumacher, A Constructive FPT Algorithm for Integer Cone Optimization with Convex Costs, arXiv:2609.31328 (preprint), Lemma 13, p.15 (integer feasibility over $\hat K_R(\gamma)$ via a separation oracle and lifting; cf. Dadush 2012)

import Mathlib
import Definitions.hex_10.hex_1d.Def_OnlineCRS_Combine_Sym
import Definitions.hex_a0.hex_30.Def_OnlineCRS_Combine_bit
import Definitions.hex_a4.hex_d1.Def_OnlineCRS_Combine_encNat
import Definitions.hex_76.hex_57.Def_OnlineCRS_Combine_encRat
import Definitions.hex_7d.hex_b2.Def_IntConeFPT_Machine
import Definitions.hex_46.hex_bc.Def_IntConeFPT_Instance
import Definitions.hex_13.hex_0a.Def_IntConeFPT_Problem
import Definitions.hex_29.hex_6f.Def_IntConeFPT_Residue
import Definitions.hex_f5.hex_46.Def_IntConeFPT_Formulation
import Definitions.hex_87.hex_2c.Def_BuhaiPapers_Background_Encoding
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_a2.hex_96.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_IntBinary
import Definitions.hex_b2.hex_86.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Option
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary
import Definitions.hex_e6.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Bits

open OnlineCRS.Combine Turing.MultiTapeTM

namespace IntConeFPT

theorem lemma13_khat_oracle :
    ∃ (C : ℕ) (Pre Psep Plift : Machine), ∀ I : Instance, I.Valid →
      ∃ Mb : ℕ, 1 ≤ Mb ∧ (OnlineCRS.Combine.encNat Mb).length ≤ (encInstance I).length ^ C ∧
      ∀ (Nmax : ℕ) (R : Cand I), IsCandidate I R → ∀ γ : ℚ,
        let inp := encInstance I ++ OnlineCRS.Combine.encNat Nmax ++ [3] ++ encCand R ++
          OnlineCRS.Combine.encRat γ ++ [3]
        let frm : List Sym → List Sym → List Sym := fun x y => x.flatMap (fun s => [0, s]) ++ 1 :: y
        let sw : List Bool → List Sym := fun u => u.map bit
        let ctx := frm inp (OnlineCRS.Combine.encNat Mb)
        let ρ : ℕ := max 1 (Nmax * Mb)
        let nb : ℕ := ∑ t, (R t).length
        let n : ℕ := nb * (I.d + 1)
        -- engine layout: block `⟨t, i⟩`, slot `j : Fin (d+1)` (slots `< d`: `z_j`, slot `d`: `n`)
        let e : (Σ t : Fin I.τ, Fin (R t).length) × Fin (I.d + 1) ≃ Fin n :=
          (Equiv.prodCongr finSigmaFinEquiv (Equiv.refl _)).trans finProdFinEquiv
        let blk : (Fin n → ℝ) → (t : Fin I.τ) → Fin (R t).length → (Fin I.d → ℝ) × ℝ :=
          fun x t i => (fun j => x (e (⟨t, i⟩, Fin.castSucc j)), x (e (⟨t, i⟩, Fin.last I.d)))
        let S : ℕ := (inp.length + n * (Nat.size ρ + 2) + 2) ^ C
        let T : List Sym → ℝ := fun w => (2 : ℝ) ^ (C * I.d ^ 3) * ((w.length : ℝ) + 2) ^ C
        -- box
        (∀ zn ∈ Khat I R Nmax γ, ∀ t i, 0 ≤ (zn t i).2 ∧ (zn t i).2 ≤ (ρ : ℝ) ∧
          ∀ j, |(zn t i).1 j| ≤ (ρ : ℝ)) ∧
        -- pre-processing
        RunsWithin Pre inp (frm ctx (sw (encPair encUnary encNat (n, ρ))))
          (((inp.length : ℝ) + 2) ^ C) ∧
        ∃ sep : (Fin n → ℤ) → Option (Fin n → ℚ),
          -- strict separation at integer points
          (∀ y : Fin n → ℤ, sep y = none → blk (fun l => (y l : ℝ)) ∈ Khat I R Nmax γ) ∧
          (∀ (y : Fin n → ℤ) (c : Fin n → ℚ), sep y = some c → ∀ x : Fin n → ℝ,
            blk x ∈ Khat I R Nmax γ → ∑ l, (c l : ℝ) * x l < ∑ l, (c l : ℝ) * (y l : ℝ)) ∧
          -- cut heights
          (∀ (y : Fin n → ℤ) (c : Fin n → ℚ), sep y = some c → ∀ l,
            |(c l).num| ≤ ((2 ^ S : ℕ) : ℤ) ∧ (c l).den ≤ 2 ^ S) ∧
          -- the separation machine (query word = engine query framed by the context)
          (∀ y : List ℤ,
            RunsWithin Psep (frm ctx (sw (encList encIntBin y)))
              (0 :: sw (encOption (encList Encoding.encRat)
                ((sep (fun l => y.getD l 0)).map List.ofFn)))
              (T (frm ctx (sw (encList encIntBin y))))) ∧
          -- the lift machine
          RunsWithin Plift (frm ctx [0]) (encLift (R := R) none) (T (frm ctx [0])) ∧
          ∀ y : Fin n → ℤ, blk (fun l => (y l : ℝ)) ∈ Khat I R Nmax γ →
            ∃ s : (t : Fin I.τ) → Fin (R t).length → (Fin I.d → ℤ) × (Fin I.k → ℚ) × ℕ,
              (∀ t i, (∀ j, (s t i).1 j = y (e (⟨t, i⟩, Fin.castSucc j))) ∧
                ((s t i).2.2 : ℤ) = y (e (⟨t, i⟩, Fin.last I.d))) ∧
              (fun t i => ((fun j => ((s t i).1 j : ℝ)), (fun j => ((s t i).2.1 j : ℝ)),
                ((s t i).2.2 : ℝ))) ∈ K I R Nmax γ ∧
              RunsWithin Plift (frm ctx (1 :: sw (encList encIntBin (List.ofFn y))))
                (encLift (R := R) (some s)) (T (frm ctx (1 :: sw (encList encIntBin (List.ofFn y))))) := by sorry

end IntConeFPT
