-- Prove2me | Theorems.hex_66.hex_a4.Thm_Formalism_MainNotions_flipOneThree_Pf_rho_inf_mem
-- name    : Formalism.MainNotions.flipOneThree.Pf.rho_inf_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:03:37.111757+00:00
-- url     : https://prove2.me/theorems/66a4efde-05db-5f7f-96a6-d53667d33ca4
-- title:
--   Pf: rho inf mem
-- statement:
--   The Pf construction uses the rho inf mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L84-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LatticeCountPrimeMonoLevel.lean#L84-L111

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)

theorem Formalism.MainNotions.flipOneThree.Pf.rho_inf_mem (t c : ℕ) (D : ℝ) :
    RhoL R lam0 t c D ((1 - sInf {κ : ℝ | 0 ≤ κ ∧ RhoL R lam0 t c D ((1 - κ) * dL R lam0)}) * dL R lam0) := by sorry
