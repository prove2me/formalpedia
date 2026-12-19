-- Prove2me | Theorems.hex_95.hex_8c.Thm_GlobalTheory_LambdaValuationPowers_Smooth_smoothed_pres
-- name    : GlobalTheory.LambdaValuationPowers.Smooth.smoothed_pres
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T18:51:18.707638+00:00
-- url     : https://prove2.me/theorems/958cdb31-3909-55f0-86b7-ad206ed972c8
-- title:
--   Smooth: smoothed pres
-- statement:
--   The Smooth construction uses the smoothed pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedPresOfShCoc.lean#L35-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothedPresOfShCoc.lean#L35-L162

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

theorem GlobalTheory.LambdaValuationPowers.Smooth.smoothed_pres [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω) (hA : OverL l A) (c : Coef l)
    (ν : G ℚ Ω → (Qbar l)ˣ) (Z : ∀ r : ℕ, G ℚ Ω → (ZMod (l ^ r))ˣ → Qbar l)
    (hL : ∀ r, Layer2 c A ν r (Z r)) (hc : ∀ r, Continuous fun s => Z r s 1)
    (hI : ∀ s ∈ Ine (F := ℚ) A, ν s = 1) (d₀ : ℕ) (hd₀ : Nat.Coprime d₀ l) (m : ℕ) (ζ : Ω)
    (hζ : IsPrimitiveRoot ζ (l ^ m)) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Polynomial Ω) (o : ι → Qbar l),
      HTPresNuOfPolys A c m 0 (fun r s y => Z r s y - (d₀ : Qbar l) * Z r s (y * ZMod.unitOfCoprime d₀ (Nat.Coprime.pow_right r hd₀)))
        ζ P o := by sorry
