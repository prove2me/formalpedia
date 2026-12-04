-- Prove2me | Theorems.hex_54.hex_2e.Thm_GlobalTheory_EtC_FracAway_spMap_comp
-- name    : GlobalTheory.EtC.FracAway.spMap_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:45:12.722875+00:00
-- url     : https://prove2.me/theorems/542e0c9f-cbac-58c0-b64c-fa85ee827016
-- title:
--   Frac Away: sp Map comp
-- statement:
--   The Frac Away construction uses the sp Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassVanishesAwayNonzeroNonunitDomain.lean#L107-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassVanishesAwayNonzeroNonunitDomain.lean#L107-L110

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyTwistedFilteredColimitContinuityStatement
import Definitions.hex_d7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassVanishesAwayNonzeroNonunitDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.AffineCurveNbhd
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FracAway
variable (B : Type) [CommRing B] [IsDomain B]
variable {B}

theorem GlobalTheory.EtC.FracAway.spMap_comp {A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A''] (f : A →+* A') (g : A' →+* A'') :
    spMap (g.comp f) = spMap g ≫ spMap f := by sorry
