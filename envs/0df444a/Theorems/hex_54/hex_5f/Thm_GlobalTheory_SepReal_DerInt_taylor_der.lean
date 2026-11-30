-- Prove2me | Theorems.hex_54.hex_5f.Thm_GlobalTheory_SepReal_DerInt_taylor_der
-- name    : GlobalTheory.SepReal.DerInt.taylor_der
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:50:13.41402+00:00
-- url     : https://prove2.me/theorems/545f8a87-d324-5eb2-9637-353e3f31c922
-- title:
--   Der Int: taylor der
-- statement:
--   The Der Int construction uses the taylor der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TranslateCoefficientDerivativeIntegralBoundsOfLa.lean#L14-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TranslateCoefficientDerivativeIntegralBoundsOfLa.lean#L14-L48

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DKerHasCompactSupport
import Definitions.hex_41.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateCoefficientDerivativeIntegralBoundsOfLa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.DerInt

theorem GlobalTheory.SepReal.DerInt.taylor_der (f f1 f2 : ℝ → ℂ) (τ M : ℝ) (hf : ∀ t, HasDerivAt f (f1 t) t) (hf1 : ∀ t, HasDerivAt f1 (f2 t) t)
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ τ ^ 2) (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f2 t‖ ≤ M) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ‖f1 0‖ ≤ (2 + M) * τ := by sorry
