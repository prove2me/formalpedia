-- Prove2me | Theorems.hex_a8.hex_ab.Thm_Formalism_MainNotions_flipOneThree_Pf_tn_rowAct_C
-- name    : Formalism.MainNotions.flipOneThree.Pf.tn_rowAct_C
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:04:48.776689+00:00
-- url     : https://prove2.me/theorems/a8abbcf3-237e-5d76-8bea-206134f94c8f
-- title:
--   Pf: tn row Act C
-- statement:
--   The Pf construction uses the tn row Act C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/Tensor.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/Tensor.lean#L34-L35

import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.tn_rowAct_C {K : Type} [CommRing K] {r n : ℕ} (g : Matrix (Fin r) (Fin r) K) (c : K) :
    rowAct K (n := n) g (C c) = C c := by sorry
