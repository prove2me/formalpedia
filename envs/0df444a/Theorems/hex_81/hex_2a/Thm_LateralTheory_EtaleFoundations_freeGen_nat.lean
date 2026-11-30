-- Prove2me | Theorems.hex_81.hex_2a.Thm_LateralTheory_EtaleFoundations_freeGen_nat
-- name    : LateralTheory.EtaleFoundations.freeGen_nat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:30:32.574218+00:00
-- url     : https://prove2.me/theorems/812aa6bc-32fe-547a-96e2-8b7ad5317792
-- title:
--   Etale Foundations: free Gen nat
-- statement:
--   The Etale Foundations construction uses the free Gen nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCochainEvaluationNaturalInRestriction.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCochainEvaluationNaturalInRestriction.lean#L28-L37

import Definitions.hex_a4.hex_b5.Def_Development_EtaleCohomology_TateTwists_UnitClassSpec
import Definitions.hex_e5.hex_0c.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationNaturalInRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.freeGen_nat {R : Type} [CommRing R] (P : PSh) {V U : Scheme.{0}} (g : V ⟶ U) (x : P.obj (op U)) :
    (((free R).obj P).obj.map g.op).hom (freeGen R P U x) = freeGen R P V (P.map g.op x) := by sorry
