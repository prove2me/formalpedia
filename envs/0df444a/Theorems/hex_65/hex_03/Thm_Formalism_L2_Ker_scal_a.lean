-- Prove2me | Theorems.hex_65.hex_03.Thm_Formalism_L2_Ker_scal_a
-- name    : Formalism.L2.Ker.scal_a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:37:57.09415+00:00
-- url     : https://prove2.me/theorems/6503fb96-e622-59ce-927e-2abc3ea20ce1
-- title:
--   Ker: scal a
-- statement:
--   The Ker construction uses the scal a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThEquivPOf.lean#L74-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThEquivPOf.lean#L74-L82

import Mathlib
import Definitions.hex_11.hex_75.Def_Formalism_LocalToGlobal_KernelLattices_ThEquiv
import Definitions.hex_b0.hex_cf.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_AtZeroCompProdX
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_b9.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} (A : Amb X) {a b : ℕ} (Sall SB : Finset (HeightOneSpectrum (𝓞 X.E))) (D : ℕ)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ) (mI : SB → X.E → X.K)
  (lam : X.Tau → DomWeight a) (lam' : X.Tau → DomWeight b) (n : X.Tau → ℕ)

theorem Formalism.L2.Ker.scal_a {ι K : Type} [Fintype ι] [Field K] (d : ι → K) (hd : ∀ τ, d τ ≠ 0) (e s : ι → ℤ) (n : ι → ℕ) (B : ℕ)
    (hw : ∀ τ, (n τ : ℤ) + (B : ℤ) - e τ = s τ) :
    (∏ τ, d τ ^ (-(e τ))) * (∏ τ, d τ) ^ (B : ℤ) * ∏ τ, d τ ^ n τ = ∏ τ, (d τ)⁻¹ ^ (-(s τ)) := by sorry
