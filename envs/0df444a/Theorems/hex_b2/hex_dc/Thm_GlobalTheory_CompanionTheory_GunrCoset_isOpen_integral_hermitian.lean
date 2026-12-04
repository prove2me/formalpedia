-- Prove2me | Theorems.hex_b2.hex_dc.Thm_GlobalTheory_CompanionTheory_GunrCoset_isOpen_integral_hermitian
-- name    : GlobalTheory.CompanionTheory.GunrCoset.isOpen_integral_hermitian
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:13:22.305033+00:00
-- url     : https://prove2.me/theorems/b2dc9be7-9c64-50ae-99c8-93de2c94b282
-- title:
--   Gunr Coset: is Open integral hermitian
-- statement:
--   The Gunr Coset construction uses the is Open integral hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosetMeasureFormula.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosetMeasureFormula.lean#L33-L44

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_53.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetMeasureFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GunrCoset
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.GunrCoset.isOpen_integral_hermitian (σ : E →ₐ[F] E) (n : ℕ) {v : HeightOneSpectrum (𝓞 F)} (S : Subring (Fv F v ⊗[F] E))
    (hS : IsOpen (S : Set (Fv F v ⊗[F] E))) :
    IsOpen (H0 S σ n : Set (HermR (Fv F v) σ n)) := by sorry
