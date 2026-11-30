-- Prove2me | Theorems.hex_aa.hex_60.Thm_PI_SchurPlaces_LeviLA_hJ_X_left
-- name    : PI.SchurPlaces.LeviLA.hJ_X_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:24:58.424514+00:00
-- url     : https://prove2.me/theorems/aa602dc3-3294-517c-bff6-e5bec92dae0b
-- title:
--   Levi LA: h J X left
-- statement:
--   The Levi LA construction uses the h J X left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L102-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L102-L107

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

theorem PI.SchurPlaces.LeviLA.hJ_X_left {x p : Fin n → ℂ} (hx : x ∈ Xs e) (hp : ∀ a, hJ ε (e a) p = 0) : hJ ε x p = 0 := by sorry
