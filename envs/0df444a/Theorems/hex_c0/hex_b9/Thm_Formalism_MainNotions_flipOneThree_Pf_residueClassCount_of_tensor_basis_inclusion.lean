-- Prove2me | Theorems.hex_c0.hex_b9.Thm_Formalism_MainNotions_flipOneThree_Pf_residueClassCount_of_tensor_basis_inclusion
-- name    : Formalism.MainNotions.flipOneThree.Pf.residueClassCount_of_tensor_basis_inclusion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:11:30.106128+00:00
-- url     : https://prove2.me/theorems/c0b991d8-6be3-590c-b5e3-f47045864793
-- title:
--   Pf: residue Class Count of tensor basis inclusion
-- statement:
--   The Pf construction uses the residue Class Count of tensor basis inclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ResidueClassCountOfTensorBasisInclusion.lean#L123-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ResidueClassCountOfTensorBasisInclusion.lean#L123-L124

import Definitions.hex_46.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeLatRS
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility

theorem Formalism.MainNotions.flipOneThree.Pf.residueClassCount_of_tensor_basis_inclusion (hTen : RestTensor) (hD3 : DualHeightBasis) (hIncl : DualHeightInclusion) : ResidueClassCount := by sorry
