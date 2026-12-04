-- Prove2me | Theorems.hex_91.hex_b5.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_sum_mem_X
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.sum_mem_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:49:48.992422+00:00
-- url     : https://prove2.me/theorems/91b58c72-c661-5a76-8522-728c1124b186
-- title:
--   Fs LA: sum mem X
-- statement:
--   The Fs LA construction uses the sum mem X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L136-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L136-L141

import Mathlib
import Definitions.hex_90.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarSteps
import Definitions.hex_a9.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFrameLA
import Theorems.hex_83.hex_6f.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_sum_mem_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.sum_mem_X {r : ℕ} {T : E} (F : FlagG S r T) (v : Fin (r + 1) → E) (hv : v (Fin.last r) = 0) :
    ∑ a, v a • F.fvec a ∈ F.X := by sorry
