-- Prove2me | Theorems.hex_4d.hex_3b.Thm_Formalism_L2_SG_PoincareInHH_Cut_hinf_fix_nxt
-- name    : Formalism.L2.SG.PoincareInHH.Cut.hinf_fix_nxt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:43:33.282761+00:00
-- url     : https://prove2.me/theorems/4d3b6b51-f7e2-577a-b2b1-ea12432c1adf
-- title:
--   Cut: hinf fix nxt
-- statement:
--   The Cut construction uses the hinf fix nxt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHAlg.lean#L584-L590
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHAlg.lean#L584-L590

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
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.PoincareInHH.Cut.hinf_fix_nxt (η : X.B.I.Ginf) (hη : η ∈ Hinf X u) (v : InfinitePlace X.B.I.F) (a : Fin D.R.rS) :
    uMat (η v) *ᵥ nxt (fun b => rv X.B.I v (X.eR b)) (rv X.B.I v (X.zR u)) a =
      nxt (fun b => rv X.B.I v (X.eR b)) (rv X.B.I v (X.zR u)) a := by sorry
