-- Prove2me | Theorems.hex_c1.hex_a9.Thm_P2M_LateralTheory_CohomologicalPurity_imageSieve_zero__da7f53657147
-- name    : P2M_LateralTheory_CohomologicalPurity_imageSieve_zero__da7f53657147
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:29:43.133841+00:00
-- url     : https://prove2.me/theorems/c1a9e2f9-1148-443b-af1c-2f67fd6ef330
-- title:
--   P2 M Lateral Theory Cohomological Purity image Sieve zero  da7f53657147: P2 M Lateral Theory Cohomological Purity image Sieve zero  da7f53657147
-- statement:
--   The P2 M Lateral Theory Cohomological Purity image Sieve zero  da7f53657147 construction uses the P2 M Lateral Theory Cohomological Purity image Sieve zero  da7f53657147 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokPfSurj.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokPfSurj.lean#L22-L26

import Definitions.hex_04.hex_56.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPf
import Definitions.hex_c0.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCokPfSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_CohomologicalPurity_imageSieve_zero__da7f53657147 {F G : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)} (f : F ⟶ G) {T : Scheme.{0}} :
    Presheaf.imageSieve f (0 : G.obj (op T)) = ⊤ := by sorry

alias «LateralTheory».«CohomologicalPurity».«imageSieve_zero'» := P2M_LateralTheory_CohomologicalPurity_imageSieve_zero__da7f53657147
