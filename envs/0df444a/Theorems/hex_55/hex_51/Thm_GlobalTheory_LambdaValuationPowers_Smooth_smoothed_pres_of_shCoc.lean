-- Prove2me | Theorems.hex_55.hex_51.Thm_GlobalTheory_LambdaValuationPowers_Smooth_smoothed_pres_of_shCoc
-- name    : GlobalTheory.LambdaValuationPowers.Smooth.smoothed_pres_of_shCoc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T18:51:44.265499+00:00
-- url     : https://prove2.me/theorems/5551e0e5-e0b8-53ec-a74b-86f7c7027afe
-- title:
--   Smooth: smoothed pres of sh Coc
-- statement:
--   The Smooth construction uses the smoothed pres of sh Coc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedPresOfShCoc.lean#L164-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedPresOfShCoc.lean#L164-L195

import Mathlib
import Definitions.hex_1e.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaSystemFixedExponent
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AdmissibleNewformZetaData
import Definitions.hex_35.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AdmissibleHodgeTateZetaClassParams
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTPresNuOfPolys
import Definitions.hex_e7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamF
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamFROfIsLamF
import Definitions.hex_96.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamFR2
import Definitions.hex_02.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ChiProj
import Definitions.hex_7f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CoPtMu
import Definitions.hex_11.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousOfCg
import Definitions.hex_9d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedPresOfShCoc
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4
open scoped Matrix MatrixGroups
open GlobalTheory GlobalTheory.LambdaValuationPowers GlobalTheory.LambdaValuationPowers.Smooth
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LambdaValuationPowers.Smooth.smoothed_pres_of_shCoc [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω) (hA : OverL l A) (c : Coef l)
    (ρ : G ℚ Ω →* GL (Fin 2) (Qbar l))
    (hD : ∀ s ∈ Dec (F := ℚ) A, (ρ s : Matrix (Fin 2) (Fin 2) (Qbar l)) 1 0 = 0)
    (hI : ∀ s ∈ Ine (F := ℚ) A, (ρ s : Matrix (Fin 2) (Fin 2) (Qbar l)) 1 1 = 1)
    (Y : ∀ r : ℕ, G ℚ Ω → (ZMod (l ^ r))ˣ → Fin 2 → Qbar l)
    (hY : ∀ r, GlobalTheory.KA.ShCoc (fun s => (ρ s : Matrix (Fin 2) (Fin 2) (Qbar l))) (cycMod (F := ℚ) (Ω := Ω) l r)⁻¹ (Y r))
    (hc : ∀ (r n : ℕ), ∃ E0 : Finset Ω, ∀ (s s' : G ℚ Ω) (y : (ZMod (l ^ r))ˣ), (∀ z ∈ E0, s' z = z) →
      Cg n (Y r (s * s') y 1) (Y r s y 1))
    (hO : ∀ r s y, Y r s y 1 ∈ c.O) (d₀ : ℕ) (hd₀ : Nat.Coprime d₀ l) (m : ℕ) (ζ : Ω) (hζ : IsPrimitiveRoot ζ (l ^ m)) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Polynomial Ω) (o : ι → Qbar l),
      HTPresNuOfPolys A c m 0 (fun r s y => Y r s y 1 - (d₀ : Qbar l) *
        Y r s (y * ZMod.unitOfCoprime d₀ (Nat.Coprime.pow_right r hd₀)) 1) ζ P o := by sorry
