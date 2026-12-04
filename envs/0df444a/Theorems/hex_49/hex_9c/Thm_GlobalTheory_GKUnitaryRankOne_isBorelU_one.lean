-- Prove2me | Theorems.hex_49.hex_9c.Thm_GlobalTheory_GKUnitaryRankOne_isBorelU_one
-- name    : GlobalTheory.GKUnitaryRankOne.isBorelU_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:01:09.605816+00:00
-- url     : https://prove2.me/theorems/499c12c6-df54-517f-937a-481657fb4baf
-- title:
--   GKUnitary Rank One: is Borel U one
-- statement:
--   The GKUnitary Rank One construction uses the is Borel U one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalVectorValueUnitaryRankOneGindikinKarpel.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalVectorValueUnitaryRankOneGindikinKarpel.lean#L83-L85

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_b9.hex_85.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawa
import Definitions.hex_b5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalVectorValueUnitaryRankOneGindikinKarpel
import Theorems.hex_c9.hex_57.Thm_GlobalTheory_LFun_isBorelU_one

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

theorem GlobalTheory.GKUnitaryRankOne.isBorelU_one (σ : L →+* L) (n : ℕ) : IsBorelU (1 : GU σ n) := by sorry
