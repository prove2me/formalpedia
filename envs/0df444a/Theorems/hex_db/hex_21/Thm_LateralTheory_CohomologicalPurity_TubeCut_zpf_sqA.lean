-- Prove2me | Theorems.hex_db.hex_21.Thm_LateralTheory_CohomologicalPurity_TubeCut_zpf_sqA
-- name    : LateralTheory.CohomologicalPurity.TubeCut.zpf_sqA
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:29:49.350449+00:00
-- url     : https://prove2.me/theorems/db210c83-b5da-4d13-ae59-24456ca2ed49
-- title:
--   Tube Cut: zpf sq A
-- statement:
--   The Tube Cut construction uses the zpf sq A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZPf.lean#L25-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafZPf.lean#L25-L42

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_03.hex_93.Def_Development_EtaleCohomology_CohomologicalPurity_LeafZPf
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

theorem LateralTheory.CohomologicalPurity.TubeCut.zpf_sqA (X Z : Scheme.{0}) (ι : Z ⟶ X) [IsClosedImmersion ι] (V : X.affineOpens) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (ι.ker.ideal V))))
      (ι.ker.subschemeCover.f V ≫ inv ι.toImage) V.2.fromSpec ι := by sorry
