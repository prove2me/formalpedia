-- Prove2me | Theorems.hex_b3.hex_de.Thm_Formalism_MainNotions_SelectionLemmas_Pf_generator_of_segment_reductions
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.generator_of_segment_reductions
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:43:46.266733+00:00
-- url     : https://prove2.me/theorems/b3deb5e7-2d10-540d-a2bb-be41ccfb408c
-- title:
--   Pf: generator of segment reductions
-- statement:
--   The Pf construction uses the generator of segment reductions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscriminantNeZeroOfResidueNeZero.lean#L106-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/DiscriminantNeZeroOfResidueNeZero.lean#L106-L160

import Definitions.hex_8c.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_Coarse
import Definitions.hex_c3.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNeZeroOfResidueNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace

theorem Formalism.MainNotions.SelectionLemmas.Pf.generator_of_segment_reductions (C₀ : ℝ) (hLab : CoarseLabelFactorisation) (hDeg2 : TopDegreeComparison) (hDlHom : DiscriminantMultihomogeneous) (hDlNe : DiscriminantNeZero)
    (h41b : TopCountLowerBounds C₀) (hSeg : SegmentReductionLiftsMultihomogeneous C₀) (hZ : SegmentImageMultihomogeneous) (hHom : SegmentProductDegreeDetermined) : GeneratorModuloUniformiser C₀ := by sorry
