-- Prove2me | Theorems.hex_87.hex_a8.Thm_TransducerLCU_selectedClockCatalystGraph
-- name    : TransducerLCU.selectedClockCatalystGraph
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-13T14:08:33.869777+00:00
-- url     : https://prove2.me/theorems/87a88563-560f-5248-b4c5-9a26d2bb1300
-- title:
--   Exact history Gram matrix of the shared clock transducer
-- statement:
--   For a shared family with unitary primitive matrices, let $M=\bigoplus_j U_j$ be the direct sum of the branch circuits. The shared clock action $S_V$ has a catalyst map $\Gamma$ satisfying $S_V[I;\Gamma]=[M;\Gamma]$. The Gram matrix $\Gamma^\dagger\Gamma$ is diagonal, with scalar $C_j$ on the old clock-zero sector of branch $j$. This includes branches with no slots, which give zero catalyst.
-- source:
--   The clock histories of Lemma 3.1 and the shared clock construction of Theorem 4.1 in arXiv:2609.40073v1.

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix TransducerLCU

theorem TransducerLCU.selectedClockCatalystGraph {Sys Sig Ix : Type} [Fintype Sys] [DecidableEq Sys]
    [Fintype Sig] [DecidableEq Sig] [Fintype Ix] [DecidableEq Ix] {r : ℕ}
    (D : SharedCircuits (Sig × Sys) Ix r) (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ)
    (hP : ∀ k, P k ∈ Matrix.unitaryGroup _ ℂ) :
    let M : Matrix (Ix × (Sig × Sys)) (Ix × (Sig × Sys)) ℂ :=
      fun x y => if x.1 = y.1 then D.U P x.1 x.2 y.2 else 0
    ∃ Γ : Matrix (D.SelIdx × (Sig × Sys)) (Ix × (Sig × Sys)) ℂ,
      selectTransducer D P * Matrix.fromRows (1 : Matrix (Ix × (Sig × Sys)) (Ix × (Sig × Sys)) ℂ) Γ =
        Matrix.fromRows M Γ ∧
      Γᴴ * Γ = Matrix.diagonal (fun x : Ix × (Sig × Sys) => (D.C x.1 : ℂ)) := by sorry
