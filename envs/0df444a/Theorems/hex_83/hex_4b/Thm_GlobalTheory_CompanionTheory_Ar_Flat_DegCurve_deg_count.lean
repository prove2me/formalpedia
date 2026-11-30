-- Prove2me | Theorems.hex_83.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DegCurve_deg_count
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.deg_count
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:37:05.590246+00:00
-- url     : https://prove2.me/theorems/834bc57e-6318-4034-ac40-266ade84f76b
-- title:
--   Deg Curve: deg count
-- statement:
--   The Deg Curve construction uses the deg count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SplitHermitianGeneratorsExist.lean#L318-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SplitHermitianGeneratorsExist.lean#L318-L351

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistApply
import Definitions.hex_96.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactFirstTermBundle
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
import Definitions.hex_30.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FilteredExactSequenceProjectorBundlesStatement
import Definitions.hex_90.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleBasisLatticeBundleFreeStatement
import Definitions.hex_40.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgebraActionBundleFiltrationStepStatement
import Definitions.hex_34.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealDescendingOneDimQuotientStatement
import Definitions.hex_53.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegCurve
open GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
variable {K : Type} [Field K] (C : ACurve K) {V : Type} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem GlobalTheory.CompanionTheory.Ar.Flat.DegCurve.deg_count (L : C.I → AddSubgroup V) (k A : Type) [Field k] [Algebra k K] [CommRing A]
    [Algebra k A] [Finite A] (τ : A →+* Module.End K V) (r : ℕ) (χ : A →ₐ[k] k) (e : A)
    (hL : IsBun C L) (hτ : ∀ a, IsHom C L L (τ a))
    (hτk : ∀ (c : k) (x : V), τ (algebraMap k A c) x = algebraMap k K c • x)
    (hk : ∀ i (c : k), C.v i (algebraMap k K c) ≤ 1) (hfree : ∀ i, FreeAt C k τ L r i)
    (he : IsIdempotentElem e) (h1 : χ e = 1)
    (hnil : ∀ t ∈ RingHom.ker χ, IsNilpotent (e * t)) :
    ∃ n : ℕ, 0 < n ∧ subDeg C L (LinearMap.range (τ e)) =
      n * deg C (quot C L (idealV τ (RingHom.ker χ))) := by sorry
