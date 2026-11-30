-- Prove2me | Theorems.hex_6d.hex_2b.Thm_GlobalTheory_PZ_LTExist_finrank_inf_maximalUnramifiedExtension
-- name    : GlobalTheory.PZ.LTExist.finrank_inf_maximalUnramifiedExtension
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:06:43.135843+00:00
-- url     : https://prove2.me/theorems/6d2b1b2b-b6bc-53d7-a5da-315dc000e186
-- title:
--   LTExist: finrank inf maximal Unramified Extension
-- statement:
--   The LTExist construction uses the finrank inf maximal Unramified Extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramifiedExtension.lean#L18-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinrankInfMaximalUnramifiedExtension.lean#L18-L39

import Mathlib
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LtSeries
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_0d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInfMaximalUnramifiedExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.LTExist
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem GlobalTheory.PZ.LTExist.finrank_inf_maximalUnramifiedExtension {Ω : Type} [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
    [IsGalois K Ω] (L : IntermediateField K Ω) [FiniteDimensional K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L] :
    Module.finrank K ↥(L ⊓ maximalUnramifiedExtension K Ω) = residueDegree K L := by sorry
