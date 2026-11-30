-- Prove2me | Theorems.hex_a6.hex_64.Thm_Formalism_L2_SG_PoincareInHH_Cut_conj_sub_mulVec
-- name    : Formalism.L2.SG.PoincareInHH.Cut.conj_sub_mulVec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:43:25.071671+00:00
-- url     : https://prove2.me/theorems/a664b0c2-ffb9-5cca-bf48-189541cfbe90
-- title:
--   Cut: conj sub mul Vec
-- statement:
--   The Cut construction uses the conj sub mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHAlg.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHAlg.lean#L67-L71

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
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
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.PoincareInHH.Cut.conj_sub_mulVec (h n : X.B.I.Gf) (y : VA X.B.I) :
    (X.B.I.fmat (h * n * h⁻¹) - 1) *ᵥ y =
      X.B.I.fmat h *ᵥ ((X.B.I.fmat n - 1) *ᵥ (X.B.I.fmat h⁻¹ *ᵥ y)) := by sorry
