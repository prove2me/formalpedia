-- Prove2me | Theorems.hex_5e.hex_ad.Thm_GlobalTheory_PZ_LTExists_finrank_inf_maximalUnramified
-- name    : GlobalTheory.PZ.LTExists.finrank_inf_maximalUnramified
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:06:42.596131+00:00
-- url     : https://prove2.me/theorems/5ead817b-60ed-5b79-8a6c-0cef9a72bb19
-- title:
--   LTExists: finrank inf maximal Unramified
-- statement:
--   The LTExists construction uses the finrank inf maximal Unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramified.lean#L19-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramified.lean#L19-L49

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_2f.hex_ee.Def_GroundTheory_LocalFields_LubinTateUnramified
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_a9.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup IntermediateField
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTExists
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {Ω : Type} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra F Ω] [ValuativeExtension F Ω] [Algebra.IsAlgebraic F Ω]

theorem GlobalTheory.PZ.LTExists.finrank_inf_maximalUnramified [IsSepClosed Ω] [CharZero F] (E : IntermediateField F Ω)
    [FiniteDimensional F E] :
    Module.finrank F ↥(E ⊓ maximalUnramifiedExtension F Ω) = residueDegree F E := by sorry
