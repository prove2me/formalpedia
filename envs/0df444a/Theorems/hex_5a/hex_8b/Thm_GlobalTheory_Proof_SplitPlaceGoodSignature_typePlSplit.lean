-- Prove2me | Theorems.hex_5a.hex_8b.Thm_GlobalTheory_Proof_SplitPlaceGoodSignature_typePlSplit
-- name    : GlobalTheory.Proof.SplitPlaceGoodSignature.typePlSplit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T19:36:38.569987+00:00
-- url     : https://prove2.me/theorems/5a8b8e74-16aa-4d60-84a1-5a3646b478f5
-- title:
--   Split Place Good Signature: type Pl Split
-- statement:
--   The Split Place Good Signature construction uses the type Pl Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitPlaceGoodSignature.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitPlaceGoodSignature.lean#L32-L33

import Mathlib
import Definitions.hex_95.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaLiftOfEachRow
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_89.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitLiftOfLiftParam
import Definitions.hex_bd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceGoodSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.SplitPlaceGoodSignature
open NumberField Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.ThetaExh
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.Proof.SplitPlaceGoodSignature.typePlSplit : TypePlSplit N A := by sorry
