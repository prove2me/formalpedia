-- Prove2me | Theorems.hex_80.hex_49.Thm_GlobalTheory_FibreVanishGen_main
-- name    : GlobalTheory.FibreVanishGen.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T18:53:45.120721+00:00
-- url     : https://prove2.me/theorems/80499ca6-23e6-5fef-b44f-6eb2c733ae1b
-- title:
--   Fibre Vanish Gen: main
-- statement:
--   The Fibre Vanish Gen construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomologyVanishingSpecializes.lean#L64-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomologyVanishingSpecializes.lean#L64-L93

import Mathlib
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f6.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameDiv
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_e9.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomologyVanishingSpecializes
import Theorems.hex_92.hex_e3.Thm_GlobalTheory_AnalyticLineDerivative_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.LogPair
open scoped TensorProduct
set_option autoImplicit false
attribute [local instance] RingHom.ker_isPrime PrimeSpectrum.isPrime
noncomputable section
open GlobalTheory GlobalTheory.FibreVanishGen

theorem GlobalTheory.FibreVanishGen.main : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (C : CochainComplex (ModuleCat.{0} R) ℕ) (n : ℕ), (∀ p, n < p → IsZero (C.X p)) → (∀ p, Module.Flat R (C.X p)) → (∀ p, Module.Finite R (C.homology p)) → ∀ (κ₁ κ₂ : Type) [Field κ₁] [Field κ₂] (g₁ : R →+* κ₁) (g₂ : R →+* κ₂), RingHom.ker g₂ ≤ RingHom.ker g₁ → ∀ q : ℕ, Subsingleton ((((ModuleCat.extendScalars.{0, 0, 0} g₁).mapHomologicalComplex _).obj C).homology q) → Subsingleton ((((ModuleCat.extendScalars.{0, 0, 0} g₂).mapHomologicalComplex _).obj C).homology q) := by sorry
