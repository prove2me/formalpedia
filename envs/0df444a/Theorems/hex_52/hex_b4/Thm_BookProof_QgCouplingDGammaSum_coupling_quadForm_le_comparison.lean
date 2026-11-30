-- Prove2me | Theorems.hex_52.hex_b4.Thm_BookProof_QgCouplingDGammaSum_coupling_quadForm_le_comparison
-- name    : BookProof.QgCouplingDGammaSum.coupling_quadForm_le_comparison
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-10T10:20:02.196814+00:00
-- url     : https://prove2.me/theorems/52b44b4c-ff40-405c-a2bc-543c9dacd7ca
-- title:
--   `BookProof.QgCouplingDGammaSum.coupling_quadForm_le_comparison` {s : Finset ι} {cols : ι → ℕ → (ℕ →₀ ℂ)} (hpos : ∀ i ∈ s, IsPosCol (cols i)) {i : ι} (hi : i ∈ s) (x :...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgCouplingDGammaSum`.
--
--   `BookProof.QgCouplingDGammaSum.coupling_quadForm_le_comparison` {s : Finset ι} {cols : ι → ℕ → (ℕ →₀ ℂ)} (hpos : ∀ i ∈ s, IsPosCol (cols i)) {i : ι} (hi : i ∈ s) (x : lpFiniteModes Conf) : quadForm (dGammaOp (cols i)) x ≤ quadForm (dGammaOp (comparisonCol s cols)) x
--
--   Formalization note: Lean 4 identifier `BookProof.QgCouplingDGammaSum.coupling_quadForm_le_comparison`.

-- Generated from ChapterQgCouplingDGammaSum.lean — theorem BookProof.QgCouplingDGammaSum.coupling_quadForm_le_comparison
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Mathlib
import Definitions.hex_4a.hex_92.Def_ChapterQgCouplingDGammaSum
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.QgCouplingDGammaSum



open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.YangMillsFriedrichs

noncomputable section

variable {ι : Type*}

theorem BookProof.QgCouplingDGammaSum.coupling_quadForm_le_comparison {s : Finset ι} {cols : ι → ℕ → (ℕ →₀ ℂ)}
    (hpos : ∀ i ∈ s, IsPosCol (cols i)) {i : ι} (hi : i ∈ s) (x : lpFiniteModes Conf) :
    quadForm (dGammaOp (cols i)) x ≤ quadForm (dGammaOp (comparisonCol s cols)) x := by sorry
