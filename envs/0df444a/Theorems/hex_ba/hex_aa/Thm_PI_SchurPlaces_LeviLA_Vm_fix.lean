-- Prove2me | Theorems.hex_ba.hex_aa.Thm_PI_SchurPlaces_LeviLA_Vm_fix
-- name    : PI.SchurPlaces.LeviLA.Vm_fix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:49:32.855458+00:00
-- url     : https://prove2.me/theorems/baaa32f5-d29a-5d25-8c4c-7492040387d5
-- title:
--   Levi LA: Vm fix
-- statement:
--   The Levi LA construction uses the Vm fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L351-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L351-L353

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
variable (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)
variable {U}

theorem PI.SchurPlaces.LeviLA.Vm_fix (p : Fin n → ℂ) (hp : ∀ b, hJ ε (w b) p = 0) : Vm (ε := ε) U w *ᵥ p = p := by sorry
