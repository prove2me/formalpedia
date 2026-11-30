-- Prove2me | Theorems.hex_8e.hex_59.Thm_PI_SchurPlaces_LeviLA_hJ_cmb
-- name    : PI.SchurPlaces.LeviLA.hJ_cmb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:37:18.900521+00:00
-- url     : https://prove2.me/theorems/8e598067-53aa-4797-900d-c3bfc1cd9e37
-- title:
--   Levi LA: h J cmb
-- statement:
--   The Levi LA construction uses the h J cmb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L120-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L120-L123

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

theorem PI.SchurPlaces.LeviLA.hJ_cmb (p : Fin n → ℂ) (α β : Fin r → ℂ) (γ : ℂ) (δ : Fin k → ℂ) :
    hJ ε p (cmb e f z w α β γ δ) = ∑ a, α a * hJ ε p (e a) + ∑ a, β a * hJ ε p (f a) + γ * hJ ε p z +
      ∑ b, δ b * hJ ε p (w b) := by sorry
