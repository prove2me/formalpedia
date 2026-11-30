-- Prove2me | Theorems.hex_5e.hex_70.Thm_GlobalTheory_Honda_twistLog_additive_mod
-- name    : GlobalTheory.Honda.twistLog_additive_mod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:55:34.70342+00:00
-- url     : https://prove2.me/theorems/5e702e28-9281-4a10-a318-ced7a24a885d
-- title:
--   Honda: twist Log additive mod
-- statement:
--   The Honda construction uses the twist Log additive mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaFrobeniusTwistLogAdditiveModPrime.lean#L21-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaFrobeniusTwistLogAdditiveModPrime.lean#L21-L120

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_57.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SubstCongrModPrimeOfIntegralDerivativeStatement
import Definitions.hex_bc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PowPrimePowSubFrobeniusTwistNormLeStatement
import Definitions.hex_b1.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Points
import Definitions.hex_51.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogAdditiveModPrime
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
open Formalism.L2.Th1.C

theorem GlobalTheory.Honda.twistLog_additive_mod : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K] (l : ℕ) (σ : K →+* K),
    Unr K l σ → ∀ (f e : K⟦X⟧), IntLog f e → ∀ (i : ℕ), 0 < i → ∀ m,
      ‖MvPowerSeries.coeff m (Formalism.L2.Th1.C.be0 f e (frobOp σ l i f) (MvPowerSeries.X (0 : Fin 2))
        (MvPowerSeries.X (1 : Fin 2)))‖ ≤ ‖(l : K)‖ := by sorry
