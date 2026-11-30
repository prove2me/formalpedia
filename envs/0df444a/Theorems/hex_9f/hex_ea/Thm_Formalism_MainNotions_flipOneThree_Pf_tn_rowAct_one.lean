-- Prove2me | Theorems.hex_9f.hex_ea.Thm_Formalism_MainNotions_flipOneThree_Pf_tn_rowAct_one
-- name    : Formalism.MainNotions.flipOneThree.Pf.tn_rowAct_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:59:18.738088+00:00
-- url     : https://prove2.me/theorems/9fea8d73-1218-5511-9dd8-2c8c4ad450c9
-- title:
--   Pf: tn row Act one
-- statement:
--   The Pf construction uses the tn row Act one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/Tensor.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/Tensor.lean#L37-L43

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

theorem Formalism.MainNotions.flipOneThree.Pf.tn_rowAct_one {K : Type} [CommRing K] {r n : ℕ} (F : MvPolynomial (Fin r × Fin n) K) :
    rowAct K (n := n) (1 : Matrix (Fin r) (Fin r) K) F = F := by sorry
