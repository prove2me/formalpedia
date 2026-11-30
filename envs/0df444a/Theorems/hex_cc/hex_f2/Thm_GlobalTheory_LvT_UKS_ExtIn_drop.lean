-- Prove2me | Theorems.hex_cc.hex_f2.Thm_GlobalTheory_LvT_UKS_ExtIn_drop
-- name    : GlobalTheory.LvT.UKS.ExtIn.drop
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:44:24.232077+00:00
-- url     : https://prove2.me/theorems/ccf29cc7-605a-5453-970a-0e46ac57ac0b
-- title:
--   Ext In: drop
-- statement:
--   The Ext In construction uses the drop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExtInOfValIn.lean#L122-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExtInOfValIn.lean#L122-L135

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_83.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemFormsIffExistsEquivariantExtensionStatement
import Definitions.hex_92.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UopIsExtStatement
import Definitions.hex_c9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainTransitionIsExtKernelSum
import Definitions.hex_c0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLawsStatement
import Definitions.hex_29.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValBOfInc
import Definitions.hex_60.hex_97.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeEraseStatement
import Definitions.hex_4f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExtInOfValIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.UKS
variable {D : D7} {u : D.what₂.Word} {X : Ch D u}
variable {i : ℕ} {M : PtModel X i} (Co : M.Coord)
variable {Co}

theorem GlobalTheory.LvT.UKS.ExtIn.drop (hC : Co.Ok) {w} (hw : OverT X w) (hs : X.fm.seenP w = true) {V}
    {φ : Fn X i} (h : ExtIn Co w V φ) (A : Finset X.A.vT) (hA : A ⊆ V) :
    ExtIn Co w (V \ A)
      (((X.A.T : ℂ) ^ (∑ v ∈ A, (PtModel.lamT X i (X.fm.tauOf w v)).w ⟨0, D.R.N_pos i⟩)) • φ) := by sorry
