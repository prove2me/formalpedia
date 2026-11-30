-- Prove2me | Theorems.hex_a7.hex_b3.Thm_BookProof_QgCouplingDGammaSum_isPosCol_finsetSum
-- name    : BookProof.QgCouplingDGammaSum.isPosCol_finsetSum
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T10:17:34.319078+00:00
-- url     : https://prove2.me/theorems/a7b3b67e-7923-402b-8168-b096408a0e2e
-- title:
--   `BookProof.QgCouplingDGammaSum.isPosCol_finsetSum` {s : Finset ι} {cols : ι → ℕ → (ℕ →₀ ℂ)} (h : ∀ i ∈ s, IsPosCol (cols i)) : IsPosCol (fun k => ∑ i ∈ s, cols i k)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgCouplingDGammaSum`.
--
--   `BookProof.QgCouplingDGammaSum.isPosCol_finsetSum` {s : Finset ι} {cols : ι → ℕ → (ℕ →₀ ℂ)} (h : ∀ i ∈ s, IsPosCol (cols i)) : IsPosCol (fun k => ∑ i ∈ s, cols i k)
--
--   Formalization note: Lean 4 identifier `BookProof.QgCouplingDGammaSum.isPosCol_finsetSum`.

-- Generated from ChapterQgCouplingDGammaSum.lean — theorem BookProof.QgCouplingDGammaSum.isPosCol_finsetSum
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockSecondQuantization
open BookProof.QgCouplingDGammaSum



open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}

theorem BookProof.QgCouplingDGammaSum.isPosCol_finsetSum {s : Finset ι} {cols : ι → ℕ → (ℕ →₀ ℂ)}
    (h : ∀ i ∈ s, IsPosCol (cols i)) : IsPosCol (fun k => ∑ i ∈ s, cols i k) := by sorry
