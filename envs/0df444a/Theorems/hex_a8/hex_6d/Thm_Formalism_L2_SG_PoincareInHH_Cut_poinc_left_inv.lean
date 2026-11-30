-- Prove2me | Theorems.hex_a8.hex_6d.Thm_Formalism_L2_SG_PoincareInHH_Cut_poinc_left_inv
-- name    : Formalism.L2.SG.PoincareInHH.Cut.poinc_left_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:59:17.006067+00:00
-- url     : https://prove2.me/theorems/a86da50b-ac28-5a34-87c4-6a255a4e2635
-- title:
--   Cut: poinc left inv
-- statement:
--   The Cut construction uses the poinc left inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHCut.lean#L89-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHCut.lean#L89-L99

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {G : Type*} [Group G]

theorem Formalism.L2.SG.PoincareInHH.Cut.poinc_left_inv (Γ S : Subgroup G) (D : Set G) (hD : FoldBound.IsRightTransversal Γ S D)
    (Ph : G → ℂ) (hinv : ∀ s ∈ S, ∀ y, Ph (s * y) = Ph y) (γ : G) (hγ : γ ∈ Γ) (x : G) :
    PoincareSeriesSquareIntegrable.poinc D Ph (γ * x) = PoincareSeriesSquareIntegrable.poinc D Ph x := by sorry
