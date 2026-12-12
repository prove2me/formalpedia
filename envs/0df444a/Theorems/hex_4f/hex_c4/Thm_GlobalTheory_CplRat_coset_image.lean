-- Prove2me | Theorems.hex_4f.hex_c4.Thm_GlobalTheory_CplRat_coset_image
-- name    : GlobalTheory.CplRat.coset_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:57:57.170595+00:00
-- url     : https://prove2.me/theorems/4fc47a4d-8b6f-5165-a729-253ec1a0af99
-- title:
--   Cpl Rat: coset image
-- statement:
--   The Cpl Rat construction uses the coset image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FirstCoupledStepDatumRationalUnitaryEquivariant.lean#L85-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FirstCoupledStepDatumRationalUnitaryEquivariant.lean#L85-L106

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_f0.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChartBaseRepresentativePenultimateStep
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_6c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CouplingCosetsRightTranslateInFramesTypePrime
import Definitions.hex_e6.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseCosetRepIntegralAfterScalingAtBadPrime
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
import Definitions.hex_5f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeOneAddPrimeSmulEqOne
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FirstCoupledStepDatumRationalUnitaryEquivariant
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
noncomputable section
open GlobalTheory GlobalTheory.CplRat
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {u : Pr.Word} {j : ℕ}
open Classical

theorem GlobalTheory.CplRat.coset_image (hX : X.Ok) (hPr : Pr.Ok) {n : ℕ} (fp fq : rowSG Pr sel mu → (Sp X.E n ≃ₗ[X.E] Sp X.E n))
    (g : Sp X.E n ≃ₗ[X.E] Sp X.E n) (κ : GLQ X.E n (rowSG Pr sel mu)) (hκ : ∀ P, fq P = g * (fp P * ((κ P)⁻¹).1))
    (hr : ∀ P : rowSG Pr sel mu, GlobalTheory.TopStep.redGL n P.1 (κ P) = 1) (h1 : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → κ P = 1)
    (y0 : rowSG Pr sel mu → Sp X.E n) (hy0 : ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs → ∀ l, IntAt P.1 ((qOf P.1 : X.E) ^ 1 * y0 P l)) :
    {y | ∀ P, SameCoset sel mu cst P ((fq P).symm y) (y0 P)} =
      (fun v => g v) '' {y | ∀ P, SameCoset sel mu cst P ((fp P).symm y) (y0 P)} := by sorry
