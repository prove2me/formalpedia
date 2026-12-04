-- Prove2me | Theorems.hex_66.hex_02.Thm_PositivityTheory_RgJS_RankinSelbergUnitary_val_inv_eq
-- name    : PositivityTheory.RgJS.RankinSelbergUnitary.val_inv_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:03:31.437288+00:00
-- url     : https://prove2.me/theorems/66025548-3e7c-5bac-91d6-133003144504
-- title:
--   Rankin Selberg Unitary: val inv eq
-- statement:
--   The Rankin Selberg Unitary construction uses the val inv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/ConjugateAnalyticity/RankinSelbergUnitaryOfPole.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/ConjugateAnalyticity/RankinSelbergUnitaryOfPole.lean#L65-L69

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_a2.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_ConjugateAnalyticity_RankinSelbergUnitaryOfPole
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.RankinSelbergUnitary

theorem PositivityTheory.RgJS.RankinSelbergUnitary.val_inv_eq {E : Type} [Field E] [NumberField E] {S : Finset (HeightOneSpectrum (𝓞 E))} (χ : HChar E) (τ : ℝ)
    (h : ∀ w, ((χ.val w : ℂˣ) : ℂ) = (Ideal.absNorm w.asIdeal : ℂ) ^ (-((τ : ℂ) * Complex.I))) (w : Off E S) :
    (((χ⁻¹).val w.1 : ℂˣ) : ℂ) = (nq w : ℂ) ^ ((τ : ℂ) * Complex.I) := by sorry
