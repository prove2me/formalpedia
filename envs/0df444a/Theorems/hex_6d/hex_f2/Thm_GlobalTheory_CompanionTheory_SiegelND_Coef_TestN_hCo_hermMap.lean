-- Prove2me | Theorems.hex_6d.hex_f2.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_TestN_hCo_hermMap
-- name    : GlobalTheory.CompanionTheory.SiegelND.Coef.TestN.hCo_hermMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:23:54.65713+00:00
-- url     : https://prove2.me/theorems/6df23bdc-7cce-522e-8f08-e0f8d8243ed3
-- title:
--   Test N: h Co herm Map
-- statement:
--   The Test N construction uses the h Co herm Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianCoordinatesNaturalInRing.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianCoordinatesNaturalInRing.lean#L40-L44

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b1.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordForm
import Definitions.hex_df.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanHaarScalingNorm
import Definitions.hex_7b.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAdelicHaarCovolumeOne
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_e2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualProdIff
import Definitions.hex_86.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianCoordinatesNaturalInRing
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.TestN
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.TestN

theorem GlobalTheory.CompanionTheory.SiegelND.Coef.TestN.hCo_hermMap : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (R R' : Type) [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R'] (f : R →ₐ[F] R') (d : ℕ) (b : Module.Basis (Fin d) F E) (n : ℕ) (S : HermR R σ n) (i : Idx n d), hCo R' σ b (hermMap f σ S) i = f (hCo R σ b S i) := by sorry
