-- Prove2me | Theorems.hex_62.hex_be.Thm_P2M_GlobalTheory_CtrFil_ctr_mul__5594f55ebb71
-- name    : P2M_GlobalTheory_CtrFil_ctr_mul__5594f55ebb71
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:22:47.679+00:00
-- url     : https://prove2.me/theorems/62be54c1-17b5-5311-8622-88db1ef3f9dc
-- title:
--   P2 M Global Theory Ctr Fil ctr mul  5594f55ebb71: P2 M Global Theory Ctr Fil ctr mul  5594f55ebb71
-- statement:
--   The P2 M Global Theory Ctr Fil ctr mul  5594f55ebb71 construction uses the P2 M Global Theory Ctr Fil ctr mul  5594f55ebb71 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L22-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L22-L38

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_99.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDividedPowerFiltrationSuccLeStatement
import Definitions.hex_94.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContractionLieDerivativeDivPowerCompatFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.CtrFil
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

theorem P2M_GlobalTheory_CtrFil_ctr_mul__5594f55ebb71 (v : Derivation R B B) (x y : DR R B) :
    ctr v (x * y) = ctr v x * y + sgn x * ctr v y := by sorry

alias «GlobalTheory».«CtrFil».«ctr_mul'» := P2M_GlobalTheory_CtrFil_ctr_mul__5594f55ebb71
