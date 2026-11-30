-- Prove2me | Theorems.hex_af.hex_4d.Thm_PI_SchurPlaces_LeviLA_perp_efz
-- name    : PI.SchurPlaces.LeviLA.perp_efz
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:51:26.891226+00:00
-- url     : https://prove2.me/theorems/af4d6e0a-b809-5e52-a2ed-07bcd0f178c0
-- title:
--   Levi LA: perp efz
-- statement:
--   The Levi LA construction uses the perp efz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L204-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L204-L215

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

theorem PI.SchurPlaces.LeviLA.perp_efz (H : Frame ε e f z w) (y : Fin n → ℂ) (hy : ∀ a, hJ ε (e a) y = 0 ∧ hJ ε (f a) y = 0)
    (hz : hJ ε z y = 0) : y = ∑ b, hJ ε (w b) y • w b := by sorry
