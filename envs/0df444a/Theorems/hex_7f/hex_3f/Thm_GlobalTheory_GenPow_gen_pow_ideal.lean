-- Prove2me | Theorems.hex_7f.hex_3f.Thm_GlobalTheory_GenPow_gen_pow_ideal
-- name    : GlobalTheory.GenPow.gen_pow_ideal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:02:30.198414+00:00
-- url     : https://prove2.me/theorems/7f3f92dd-f30a-5576-815e-4853fb3eb47e
-- title:
--   Gen Pow: gen pow ideal
-- statement:
--   The Gen Pow construction uses the gen pow ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenPowIdeal.lean#L12-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenPowIdeal.lean#L12-L33

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_62.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetBundleInvertibleSectionsLocalStatement
import Definitions.hex_f6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFunctionCuttingDivisorStatement
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenPowIdeal
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.GenPow

theorem GlobalTheory.GenPow.gen_pow_ideal : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (c : Coeff l) (X : GMod Xo c) (Y : Model Xo c (RingHom.id c.F)) (BY : GlobalTheory.EffCartierData Y.X) (k : ℕ) (ρ : gen Y ⟶ gen X),
    Y.jQ ≫ ρ = X.jQ → GlobalTheory.IsAmpleLB (polOf Y k BY) →
    ∃ n : ℕ, 0 < n ∧ ∀ y : gen Y, ∃ (U : (gen X).affineOpens) (B : (gen Y).affineOpens) (hB : B.1 ≤ ρ ⁻¹ᵁ U.1)
      (T : Set Γ(gen Y, ρ ⁻¹ᵁ U.1)), y ∈ B.1 ∧
      (∀ t ∈ T, ∀ (A : (gen Y).affineOpens) (hA : A.1 ≤ ρ ⁻¹ᵁ U.1),
        resG (gen Y) hA t ∈ ((BY.idealSheaf ^ n).comap (genι Y)).ideal A) ∧
      ((BY.idealSheaf ^ n).comap (genι Y)).ideal B = Ideal.span (resG (gen Y) hB '' T) := by sorry
