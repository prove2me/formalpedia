-- Prove2me | Theorems.hex_5d.hex_fd.Thm_GlobalTheory_CoeffEmbedding_continuous_iotaOQ_of_data
-- name    : GlobalTheory.CoeffEmbedding.continuous_iotaOQ_of_data
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T09:22:49.12874+00:00
-- url     : https://prove2.me/theorems/5dfd2b35-11fd-491d-a70f-134496dce63b
-- title:
--   Coeff Embedding: continuous iota OQ of data
-- statement:
--   The Coeff Embedding construction uses the continuous iota OQ of data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousIotaOQOfData.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousIotaOQOfData.lean#L8-L10

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
import Definitions.hex_b2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIotaOQOfData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CoeffEmbedding

theorem GlobalTheory.CoeffEmbedding.continuous_iotaOQ_of_data : ∀ {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
    (N : NData R H what₂) (A : NAut N) (i : N.Loc), Continuous (iotaOQ N A i) := by sorry
