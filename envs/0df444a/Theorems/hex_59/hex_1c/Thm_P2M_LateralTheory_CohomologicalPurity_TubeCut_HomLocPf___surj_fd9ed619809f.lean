-- Prove2me | Theorems.hex_59.hex_1c.Thm_P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf___surj_fd9ed619809f
-- name    : P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf___surj_fd9ed619809f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:59.127305+00:00
-- url     : https://prove2.me/theorems/591c9388-3f63-55a9-a46c-086e6d80883f
-- title:
--   P2 M Lateral Theory Cohomological Purity Tube Cut Hom Loc Pf   surj fd9ed619809f: P2 M Lateral Theory Cohomological Purity Tube Cut Hom Loc Pf   surj fd9ed619809f
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Tube Cut Hom Loc Pf   surj fd9ed619809f construction uses the P2 M Lateral Theory Cohomological Purity Tube Cut Hom Loc Pf   surj fd9ed619809f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHomLocPf.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHomLocPf.lean#L25-L27

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_f6.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHomLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
open LateralTheory.CohomologicalPurity.TubeCut.HomLocPf
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf___surj_fd9ed619809f (K : PCx R) (n : ℕ) (T : Scheme.{0}ᵒᵖ) : Function.Surjective ((K.homologyπ n).app T).hom := by sorry

alias «LateralTheory».«CohomologicalPurity».«TubeCut».«HomLocPf».«π_surj» := P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf___surj_fd9ed619809f
