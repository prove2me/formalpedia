-- Prove2me | Theorems.hex_53.hex_f6.Thm_P2M_GlobalTheory_PDForm_ctr___mul_967643a83cef
-- name    : P2M_GlobalTheory_PDForm_ctr___mul_967643a83cef
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T06:12:17.955961+00:00
-- url     : https://prove2.me/theorems/53f661c4-1045-5c98-9e5f-a2faa14b5771
-- title:
--   P2 M Global Theory PDForm ctr   mul 967643a83cef: P2 M Global Theory PDForm ctr   mul 967643a83cef
-- statement:
--   The P2 M Global Theory PDForm ctr   mul 967643a83cef construction uses the P2 M Global Theory PDForm ctr   mul 967643a83cef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationContractionLieDerivativeDeRhamRules.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationContractionLieDerivativeDeRhamRules.lean#L24-L26

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_b4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationContractionLieDerivativeDeRhamRules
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
open GlobalTheory GlobalTheory.PDForm
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] (v : Derivation R B B)

theorem P2M_GlobalTheory_PDForm_ctr___mul_967643a83cef (ω : Ω[B⁄R]) (x : DR R B) :
    ctr v (ι1 ω * x) = v.liftKaehlerDifferential ω • x - ι1 ω * ctr v x := by sorry

alias «GlobalTheory».«PDForm».«ctr_ι_mul» := P2M_GlobalTheory_PDForm_ctr___mul_967643a83cef
