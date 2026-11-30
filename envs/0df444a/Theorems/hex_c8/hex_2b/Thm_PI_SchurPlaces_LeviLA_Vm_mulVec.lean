-- Prove2me | Theorems.hex_c8.hex_2b.Thm_PI_SchurPlaces_LeviLA_Vm_mulVec
-- name    : PI.SchurPlaces.LeviLA.Vm_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:20:47.61803+00:00
-- url     : https://prove2.me/theorems/c82bc35b-6f8b-5256-994c-553cac096a85
-- title:
--   Levi LA: Vm mul Vec
-- statement:
--   The Levi LA construction uses the Vm mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L329-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L329-L349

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
variable (U)

theorem PI.SchurPlaces.LeviLA.Vm_mulVec (w : Fin k → Fin n → ℂ) (y : Fin n → ℂ) :
    Vm (ε := ε) U w *ᵥ y = y + ∑ b, hJ ε (w b) y • (uu (ε := ε) U w b - w b) := by sorry
