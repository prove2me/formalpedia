-- Prove2me | Theorems.hex_a8.hex_04.Thm_GlobalTheory_T_satakeParameter_normSq_lt_absNorm_unitaryCusp
-- name    : GlobalTheory.T.satakeParameter_normSq_lt_absNorm_unitaryCusp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:54:42.954481+00:00
-- url     : https://prove2.me/theorems/a8042493-1b0c-52ca-8bd1-ee677c4cc60b
-- title:
--   T: satake Parameter norm Sq lt abs Norm unitary Cusp
-- statement:
--   The T construction uses the satake Parameter norm Sq lt abs Norm unitary Cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SatakeParameterNormSqLtAbsNormUnitaryCuspStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SatakeParameterNormSqLtAbsNormUnitaryCuspStatement.lean#L6-L10

import Mathlib
import Definitions.hex_02.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterNormSqLtAbsNormUnitaryCusp
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodEmptyIff
import Definitions.hex_ce.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterNormSqLtAbsNormUnitaryCuspStatement
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW Filter Topology Formalism.UG GlobalTheory.RSNonvan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.satakeParameter_normSq_lt_absNorm_unitaryCusp : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (σ : CG E a), 1 ≤ a → σ.IsUnitary → ∀ T : Finset (HeightOneSpectrum (𝓞 E)), UnrOutside T σ → ∀ w ∉ T, ∀ α ∈ sat σ w, ‖(α : ℂ)‖ ^ 2 < (Ideal.absNorm w.asIdeal : ℝ) := by sorry
