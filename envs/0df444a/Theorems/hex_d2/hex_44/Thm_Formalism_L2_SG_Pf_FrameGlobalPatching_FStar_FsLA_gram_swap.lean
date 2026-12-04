-- Prove2me | Theorems.hex_d2.hex_44.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_gram_swap
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.gram_swap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:48:48.100609+00:00
-- url     : https://prove2.me/theorems/d24473b8-1b71-58d4-b62f-c8036c1ff52c
-- title:
--   Fs LA: gram swap
-- statement:
--   The Fs LA construction uses the gram swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L45-L49

import Mathlib
import Definitions.hex_90.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarSteps
import Definitions.hex_a9.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFrameLA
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : Formalism.BasicNotions.HSpace E)
variable {S}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.gram_swap {m n : Type*} (u : n → S.V) (v : m → S.V) : gram S v u = (gram S u v)ᴴ := by sorry
