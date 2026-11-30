-- Prove2me | Theorems.hex_68.hex_9e.Thm_GlobalTheory_Honda_coefLe_mv_of_ps
-- name    : GlobalTheory.Honda.coefLe_mv_of_ps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:47:58.597452+00:00
-- url     : https://prove2.me/theorems/689e2992-9c15-45e7-96f1-1b5216e702f9
-- title:
--   Honda: coef Le mv of ps
-- statement:
--   The Honda construction uses the coef Le mv of ps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaFrobeniusTwistLogEigenModPrime.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaFrobeniusTwistLogEigenModPrime.lean#L10-L17

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_57.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SubstCongrModPrimeOfIntegralDerivativeStatement
import Definitions.hex_bc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PowPrimePowSubFrobeniusTwistNormLeStatement
import Definitions.hex_c8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogEigenModPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
open GlobalTheory GlobalTheory.Honda

theorem GlobalTheory.Honda.coefLe_mv_of_ps {K : Type} [NormedField K] {r : ℝ} {A : K⟦X⟧} (h : ∀ n, ‖coeff n A‖ ≤ r) :
    ∀ m : Unit →₀ ℕ, ‖MvPowerSeries.coeff m A‖ ≤ r := by sorry
