-- Prove2me | Theorems.hex_5f.hex_87.Thm_GlobalTheory_T_tilt_invariant_mem_reduction_of_frobenius_equation
-- name    : GlobalTheory.T.tilt_invariant_mem_reduction_of_frobenius_equation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:53:17.914675+00:00
-- url     : https://prove2.me/theorems/5f87f4ce-8eb0-5f97-bdd1-fa305dd332da
-- title:
--   T: tilt invariant mem reduction of frobenius equation
-- statement:
--   The T construction uses the tilt invariant mem reduction of frobenius equation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltInvariantMemReductionOfFrobeniusEquationStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TiltInvariantMemReductionOfFrobeniusEquationStatement.lean#L8-L9

import Mathlib
import Definitions.hex_83.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltInvariantMemReductionOfFrobeniusEquation
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_98.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltInvariantMemReductionOfFrobeniusEquationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tilt_invariant_mem_reduction_of_frobenius_equation : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (κ : Type) [Fintype κ] (x : κ → Cb l), (∀ g : ↥(GK K), bk.FixFlat g → ∀ j, autCb l (galTilt l (g : GQ l)) (x j) = x j) → (∀ (T : Type) [CommRing T] (i₁ i₂ : Cb l →+* T), (∀ y ∈ bk.OE.map (WittVector.constantCoeff (p := l) (R := Cb l)), i₁ y = i₂ y) → ∃ c : κ → κ → T, ∀ j, i₁ (x j) - i₂ (x j) = ∑ i, (i₁ (x i) - i₂ (x i)) ^ l * c i j) → ∀ j, x j ∈ bk.OE.map (WittVector.constantCoeff (p := l) (R := Cb l)) := by sorry
