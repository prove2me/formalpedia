-- Prove2me | Theorems.hex_50.hex_bb.Thm_GlobalTheory_PlaceOver_valued_algebraMap
-- name    : GlobalTheory.PlaceOver.valued_algebraMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T18:44:46.322796+00:00
-- url     : https://prove2.me/theorems/50bbd481-0f91-4aef-90f1-89951a4e465a
-- title:
--   Place Over: valued algebra Map
-- statement:
--   The Place Over construction uses the valued algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComapEqOfContinuousAdicCompletionIso.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComapEqOfContinuousAdicCompletionIso.lean#L42-L44

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_42.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocUnitApply
import Definitions.hex_bf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComapEqOfContinuousAdicCompletionIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.PlaceOver

theorem GlobalTheory.PlaceOver.valued_algebraMap {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (k : F) :
    Valued.v (algebraMap F (P.adicCompletion F) k) = P.valuation F k := by sorry
