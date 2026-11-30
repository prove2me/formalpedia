-- Prove2me | Theorems.hex_d7.hex_8a.Thm_P2M_LateralTheory_CohomologicalPurity_imageSieve_smul__b38b9b79da98
-- name    : P2M_LateralTheory_CohomologicalPurity_imageSieve_smul__b38b9b79da98
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:29:13.438289+00:00
-- url     : https://prove2.me/theorems/d78a8bb1-f49c-5733-a230-e985eaa2d86b
-- title:
--   P2 M Lateral Theory Cohomological Purity image Sieve smul  b38b9b79da98: P2 M Lateral Theory Cohomological Purity image Sieve smul  b38b9b79da98
-- statement:
--   The P2 M Lateral Theory Cohomological Purity image Sieve smul  b38b9b79da98 construction uses the P2 M Lateral Theory Cohomological Purity image Sieve smul  b38b9b79da98 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokPfSurj.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCokPfSurj.lean#L16-L20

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

theorem P2M_LateralTheory_CohomologicalPurity_imageSieve_smul__b38b9b79da98 {F G : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)} (f : F ⟶ G) {T : Scheme.{0}}
    (r : ULift.{1} R) (s : G.obj (op T)) :
    Presheaf.imageSieve f s ≤ Presheaf.imageSieve f (r • s) := by sorry

alias «LateralTheory».«CohomologicalPurity».«imageSieve_smul'» := P2M_LateralTheory_CohomologicalPurity_imageSieve_smul__b38b9b79da98
