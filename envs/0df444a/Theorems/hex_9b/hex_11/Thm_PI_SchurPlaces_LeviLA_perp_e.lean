-- Prove2me | Theorems.hex_9b.hex_11.Thm_PI_SchurPlaces_LeviLA_perp_e
-- name    : PI.SchurPlaces.LeviLA.perp_e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:24:58.134876+00:00
-- url     : https://prove2.me/theorems/9b11c1a4-43aa-5390-8fc8-5bfc7915e8bd
-- title:
--   Levi LA: perp e
-- statement:
--   The Levi LA construction uses the perp e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L191-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L191-L202

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open PI PI.SchurPlaces PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r k : ℕ}
variable {ε} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ}

theorem PI.SchurPlaces.LeviLA.perp_e (H : Frame ε e f z w) (y : Fin n → ℂ) (hy : ∀ a, hJ ε (e a) y = 0) :
    y - (hJ ε z y / hJ ε z z) • z - ∑ b, hJ ε (w b) y • w b ∈ Xs e := by sorry
