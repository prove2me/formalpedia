-- Prove2me | Theorems.hex_70.hex_64.Thm_GlobalTheory_LvT_UKS_emb_mem_Fi
-- name    : GlobalTheory.LvT.UKS.emb_mem_Fi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:40:10.37579+00:00
-- url     : https://prove2.me/theorems/706447f6-87e4-4ec7-86b7-41c87b3eba7d
-- title:
--   UKS: emb mem Fi
-- statement:
--   The UKS construction uses the emb mem Fi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExtInOfValIn.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExtInOfValIn.lean#L18-L22

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_83.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemFormsIffExistsEquivariantExtensionStatement
import Definitions.hex_92.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UopIsExtStatement
import Definitions.hex_c9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainTransitionIsExtKernelSum
import Definitions.hex_c0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLawsStatement
import Definitions.hex_29.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValBOfInc
import Definitions.hex_60.hex_97.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeEraseStatement
import Definitions.hex_4f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExtInOfValIn
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c7.hex_a7.Thm_GlobalTheory_LvT_emb_mem_Fi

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

theorem GlobalTheory.LvT.UKS.emb_mem_Fi (X : Ch D u) (i : ℕ) (x : Vl X i) : X.fm.emb i x ∈ X.fm.Fi i := by sorry
