-- Prove2me | Theorems.hex_ba.hex_49.Thm_GlobalTheory_TrEllSum_elliptic_expansion
-- name    : GlobalTheory.TrEllSum.elliptic_expansion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:06:17.323396+00:00
-- url     : https://prove2.me/theorems/ba49d7cc-1185-5b7b-94c3-d26db51b37dd
-- title:
--   Tr Ell Sum: elliptic expansion
-- statement:
--   The Tr Ell Sum construction uses the elliptic expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EllipticPart.lean#L47-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EllipticPart.lean#L47-L108

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePreimageOfNhdsZero
import Definitions.hex_db.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyUnitaryTorusOrbitalClassTrivialLocalStatement
import Definitions.hex_b1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalStableOrbitalIntegralsWellDefinedStatement
import Definitions.hex_75.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralCharpolyKernelEqStableOrbitalIntegralsStatement
import Definitions.hex_0f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTorusClassOfIrreducibleCharpolyUnitaryStatement
import Definitions.hex_16.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusCompactQuotientFiniteVolumeStatement
import Definitions.hex_04.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EllipticPart
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEllSum

theorem GlobalTheory.TrEllSum.elliptic_expansion {E : Type} [Field E] [NumberField E] {F : Subfield E} [NumberField F] {σ : E →ₐ[F] E}
    (hcm : IsCMExt F E σ) (hun : Algebra.Unramified (𝓞 F) (𝓞 E)) {r : ℕ} {J : Matrix (Fin r) (Fin r) E}
    (hJ : IsHermND σ J) (L : Submodule (𝓞 E) (Fin r → E)) [Submodule.IsLattice E L]
    {μa : ∀ w, Measure (GArch σ J w)} {μf : ∀ v, Measure (GLoc σ J v)} {μ : Measure (GAd σ J)}
    (hμ : IsRestrictedProd σ J L μa μf μ) {fa : ∀ w, GArch σ J w → ℂ} {ff : ∀ v, GLoc σ J v → ℂ}
    (ha : ∀ w, fa w ∈ CcArch σ J w) (hf : IsFinFamily σ J L ff)
    (dta : ∀ (P : PPol σ r) (w : InfinitePlace F), Measure (Tor P w.Completion))
    (dtf : ∀ (P : PPol σ r) (v : HeightOneSpectrum (𝓞 F)), Measure (Tor P (Fv F v)))
    (dt : ∀ P : PPol σ r, Measure (Tor P (AF F))) (ht : ∀ P, IsTorusMeas P (dta P) (dtf P) (dt P))
    (K : GAd σ J → ℂ)
    (hK : K = fun x => ∑ᶠ δ : {δ : GRat σ J // Irreducible δ.1.1.charpoly}, tensor σ J fa ff (x⁻¹ * ratEmb σ J δ.1 * x))
    (t : PPol σ r → ℂ)
    (hterm : t = fun P => ((torVol P (dt P)).toReal : ℂ) * (∏ᶠ v, Phi (J := J) (μf v) (dtf P v) (ff v)) *
      ∏ w, Phi (J := J) (μa w) (dta P w) (fa w)) :
    (∀ P, (torVol P (dt P) ≠ ⊤ ∧ (∀ v, PhiOK (J := J) (μf v) (dtf P v) (ff v)) ∧
      ∀ᶠ v in cofinite, Phi (J := J) (μf v) (dtf P v) (ff v) = 1) ∧ ∀ w, PhiOK (J := J) (μa w) (dta P w) (fa w)) ∧
    (Function.support t).Finite ∧ Integrable (descend (ratPts σ J) K) (quotMeasure (ratPts σ J) μ) ∧
      ∫ q, descend (ratPts σ J) K q ∂quotMeasure (ratPts σ J) μ = ∑ᶠ P, t P := by sorry
