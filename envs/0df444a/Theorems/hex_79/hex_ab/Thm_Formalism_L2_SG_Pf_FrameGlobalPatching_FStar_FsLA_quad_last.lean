-- Prove2me | Theorems.hex_79.hex_ab.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_quad_last
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.quad_last
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:50:06.500303+00:00
-- url     : https://prove2.me/theorems/79abf5b3-82ec-5ec9-958b-c459cbe15740
-- title:
--   Fs LA: quad last
-- statement:
--   The Fs LA construction uses the quad last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L89-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L89-L100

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.quad_last {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) E)
    (hA : ∀ i j, (i ≠ Fin.last r ∨ j ≠ Fin.last r) → A i j = 0) (v : Fin (r + 1) → E) :
    star v ⬝ᵥ (A *ᵥ v) = star (v (Fin.last r)) * A (Fin.last r) (Fin.last r) * v (Fin.last r) := by sorry
