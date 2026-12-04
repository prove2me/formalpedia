-- Prove2me | Theorems.hex_c0.hex_02.Thm_GlobalTheory_GKUnitaryRankOne_ordL_inv
-- name    : GlobalTheory.GKUnitaryRankOne.ordL_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:55:52.854208+00:00
-- url     : https://prove2.me/theorems/c00262e8-b9d4-52de-82a3-5d4fbc00c48e
-- title:
--   GKUnitary Rank One: ord L inv
-- statement:
--   The GKUnitary Rank One construction uses the ord L inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalVectorValueUnitaryRankOneGindikinKarpel.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalVectorValueUnitaryRankOneGindikinKarpel.lean#L70-L73

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_b9.hex_85.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawa
import Definitions.hex_b5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalVectorValueUnitaryRankOneGindikinKarpel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
open GlobalTheory GlobalTheory.GKUnitaryRankOne
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.GKUnitaryRankOne.ordL_inv {x : L} (hx : x ≠ 0) : ordL x⁻¹ = -ordL x := by sorry
