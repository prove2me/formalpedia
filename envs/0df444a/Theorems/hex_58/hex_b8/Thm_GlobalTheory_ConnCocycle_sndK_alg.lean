-- Prove2me | Theorems.hex_58.hex_b8.Thm_GlobalTheory_ConnCocycle_sndK_alg
-- name    : GlobalTheory.ConnCocycle.sndK_alg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T14:17:16.18567+00:00
-- url     : https://prove2.me/theorems/58b82838-cea4-5da4-a686-8c078ec41298
-- title:
--   Conn Cocycle: snd K alg
-- statement:
--   The Conn Cocycle construction uses the snd K alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompatibleFormsCocycleFormEqConnectionForm.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompatibleFormsCocycleFormEqConnectionForm.lean#L45-L46

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_c9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormsMapOfDividedPowerDerivationStatement
import Definitions.hex_7d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCocycleFormEqConnectionForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.ConnCocycle
attribute [local instance] GlobalTheory.Cris.opModule GlobalTheory.Cris.isCentralScalar_kaehler GlobalTheory.Cris.isScalarTower_kaehler
variable (R B : Type) [CommRing R] [CommRing B] [Algebra R B]

theorem GlobalTheory.ConnCocycle.sndK_alg (r : R) : sndK R B (algebraMap R (diagExt R B).C r) = 0 := by sorry
