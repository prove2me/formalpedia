-- Prove2me | Theorems.hex_a0.hex_28.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_gram_add_left
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.gram_add_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:50:02.869737+00:00
-- url     : https://prove2.me/theorems/a028c8ff-c7cc-5dcd-8b8e-0a2be8d74d72
-- title:
--   Fs LA: gram add left
-- statement:
--   The Fs LA construction uses the gram add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L35-L38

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

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.gram_add_left {m n : Type*} (u₁ u₂ : n → S.V) (v : m → S.V) :
    gram S (u₁ + u₂) v = gram S u₁ v + gram S u₂ v := by sorry
