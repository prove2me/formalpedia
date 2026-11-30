-- Prove2me | Theorems.hex_87.hex_98.Thm_BookProof_QgCouplingDGammaSum_isHermCol_finsetSum
-- name    : BookProof.QgCouplingDGammaSum.isHermCol_finsetSum
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T10:17:30.995975+00:00
-- url     : https://prove2.me/theorems/879873e8-2b1f-4802-979f-cac1131ebd0c
-- title:
--   `BookProof.QgCouplingDGammaSum.isHermCol_finsetSum` {s : Finset ι} {cols : ι → ℕ → (ℕ →₀ ℂ)} (h : ∀ i ∈ s, IsHermCol (cols i)) : IsHermCol (fun k => ∑ i ∈ s, cols i k)
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgCouplingDGammaSum`.
--
--   `BookProof.QgCouplingDGammaSum.isHermCol_finsetSum` {s : Finset ι} {cols : ι → ℕ → (ℕ →₀ ℂ)} (h : ∀ i ∈ s, IsHermCol (cols i)) : IsHermCol (fun k => ∑ i ∈ s, cols i k)
--
--   Formalization note: Lean 4 identifier `BookProof.QgCouplingDGammaSum.isHermCol_finsetSum`.

-- Generated from ChapterQgCouplingDGammaSum.lean — theorem BookProof.QgCouplingDGammaSum.isHermCol_finsetSum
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

theorem BookProof.QgCouplingDGammaSum.isHermCol_finsetSum {s : Finset ι} {cols : ι → ℕ → (ℕ →₀ ℂ)}
    (h : ∀ i ∈ s, IsHermCol (cols i)) : IsHermCol (fun k => ∑ i ∈ s, cols i k) := by sorry
