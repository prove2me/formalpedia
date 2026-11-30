-- Prove2me | Theorems.hex_ae.hex_dd.Thm_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_exact_bdy
-- name    : LateralTheory.CohomologicalPurity.TubeCut.HomLocPf.exact_bdy
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:54:57.852539+00:00
-- url     : https://prove2.me/theorems/aedda467-5401-5d0a-9b68-285b21c17245
-- title:
--   Hom Loc Pf: exact bdy
-- statement:
--   The Hom Loc Pf construction uses the exact bdy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHomLocPf.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHomLocPf.lean#L16-L19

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

theorem LateralTheory.CohomologicalPurity.TubeCut.HomLocPf.exact_bdy (K : PCx R) (n : ℕ) (T : Scheme.{0}ᵒᵖ) :
    ((ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
      (K.toCycles_comp_homologyπ _ _)).map ((evaluation _ _).obj T)).Exact := by sorry
