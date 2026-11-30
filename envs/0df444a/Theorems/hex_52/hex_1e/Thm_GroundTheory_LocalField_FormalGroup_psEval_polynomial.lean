-- Prove2me | Theorems.hex_52.hex_1e.Thm_GroundTheory_LocalField_FormalGroup_psEval_polynomial
-- name    : GroundTheory.LocalField.FormalGroup.psEval_polynomial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:33:01.900421+00:00
-- url     : https://prove2.me/theorems/521e03b8-8e62-55bc-8e33-fe5741c3da60
-- title:
--   Formal Group: ps Eval polynomial
-- statement:
--   The Formal Group construction uses the ps Eval polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L17-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean#L17-L39

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K]

theorem GroundTheory.LocalField.FormalGroup.psEval_polynomial {M : Type*} [CommRing M] [Algebra K M] [TopologicalSpace M]
    [T2Space M] (p : 𝒪[K][X]) (x : M) :
    psEval (p : PowerSeries 𝒪[K]) (fun _ => x) = aeval x (p.map (algebraMap 𝒪[K] K)) := by sorry
