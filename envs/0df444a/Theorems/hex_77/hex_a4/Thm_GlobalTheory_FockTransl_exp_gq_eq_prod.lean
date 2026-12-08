-- Prove2me | Theorems.hex_77.hex_a4.Thm_GlobalTheory_FockTransl_exp_gq_eq_prod
-- name    : GlobalTheory.FockTransl.exp_gq_eq_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:27:05.894921+00:00
-- url     : https://prove2.me/theorems/77a4fbf6-ec79-5f2b-aa54-1160f67634bd
-- title:
--   Fock Transl: exp gq eq prod
-- statement:
--   The Fock Transl construction uses the exp gq eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableConjMonomialBargmannGaussian.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableConjMonomialBargmannGaussian.lean#L23-L30

import Mathlib
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_01.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableConjMonomialBargmannGaussian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
noncomputable section
open GlobalTheory GlobalTheory.FockTransl

theorem GlobalTheory.FockTransl.exp_gq_eq_prod {ι : Type} [Fintype ι] {a b : ℕ} (c : ι → ℝ) (z : VCx ι a b) :
    (Real.exp (-gq c z / 2) : ℂ) = ∏ τ, ∏ i, ∏ j, (Real.exp (-(c τ * ‖z τ i j‖ ^ 2) / 2) : ℂ) := by sorry
