-- Prove2me | Theorems.hex_72.hex_0c.Thm_GlobalTheory_CompanionTheory_SkewSpec_functional_aeval
-- name    : GlobalTheory.CompanionTheory.SkewSpec.functional_aeval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:32:18.00358+00:00
-- url     : https://prove2.me/theorems/720c95a2-92a4-5d24-9962-69bd496fd5fa
-- title:
--   Skew Spec: functional aeval
-- statement:
--   The Skew Spec construction uses the functional aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SkewOperatorBoundedByPolynomialRoots.lean#L23-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SkewOperatorBoundedByPolynomialRoots.lean#L23-L34

import Mathlib
import Definitions.hex_4d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IoInjective
import Definitions.hex_63.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOfCommute
import Definitions.hex_8d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOperatorBoundedByPolynomialRoots
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct Topology InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SkewSpec

theorem GlobalTheory.CompanionTheory.SkewSpec.functional_aeval {A : Type} [AddCommGroup A] [Module ℂ A]
    (φ : A → ℂ) (hadd : ∀ a b, φ (a + b) = φ a + φ b) (hsmul : ∀ (c : ℂ) a, φ (c • a) = c * φ a)
    (S : Module.End ℂ A) (c : ℂ)
    (h : ∀ v, φ (S v) = c * φ v) (p : Polynomial ℂ) (v : A) :
    φ (Polynomial.aeval S p v) = p.eval c * φ v := by sorry
