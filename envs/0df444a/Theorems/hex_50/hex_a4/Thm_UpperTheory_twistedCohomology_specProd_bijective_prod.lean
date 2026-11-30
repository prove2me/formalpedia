-- Prove2me | Theorems.hex_50.hex_a4.Thm_UpperTheory_twistedCohomology_specProd_bijective_prod
-- name    : UpperTheory.twistedCohomology_specProd_bijective_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:55:18.650163+00:00
-- url     : https://prove2.me/theorems/50a471e6-c612-522d-aee1-648d9d978309
-- title:
--   Upper Theory: twisted Cohomology spec Prod bijective prod
-- statement:
--   The Upper Theory construction uses the twisted Cohomology spec Prod bijective prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TwistedCohomologySpecProdBijectiveProd.lean#L180-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TwistedCohomologySpecProdBijectiveProd.lean#L180-L185

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_0b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeHomSections
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleChainsDiscBiprodDescIsIso
import Definitions.hex_b2.hex_cd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TwistedCohomologySpecProdBijectiveProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

theorem UpperTheory.twistedCohomology_specProd_bijective_prod :
    ∀ (q : ℕ) (A B : Type) [CommRing A] [CommRing B] (n i : ℤ), Function.Bijective fun x : Ht q (sp (A × B)) n i => (pull _ (spMap (RingHom.fst A B)) (tw q i) n x, pull _ (spMap (RingHom.snd A B)) (tw q i) n x) := by sorry
