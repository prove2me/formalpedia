-- Prove2me | Theorems.hex_a6.hex_aa.Thm_P2M_GlobalTheory_T_continuous_iotaOQ__00ee0968c687
-- name    : P2M_GlobalTheory_T_continuous_iotaOQ__00ee0968c687
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:14:47.546908+00:00
-- url     : https://prove2.me/theorems/a6aa8ddb-56ed-50b1-8029-ac8f1ab4071d
-- title:
--   P2 M Global Theory T continuous iota OQ  00ee0968c687: P2 M Global Theory T continuous iota OQ  00ee0968c687
-- statement:
--   The P2 M Global Theory T continuous iota OQ  00ee0968c687 construction uses the P2 M Global Theory T continuous iota OQ  00ee0968c687 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousIotaOQOfDataStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousIotaOQOfDataStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIotaOQOfData
import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_c5.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIotaOQOfDataStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_continuous_iotaOQ__00ee0968c687 : ∀ {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc), Continuous (iotaOQ N A i) := by sorry

alias «GlobalTheory».«T».«continuous_iotaOQ'» := P2M_GlobalTheory_T_continuous_iotaOQ__00ee0968c687
