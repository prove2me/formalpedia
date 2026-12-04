-- Prove2me | Theorems.hex_d8.hex_81.Thm_GlobalTheory_Pst_SumOneField_wdLin_comp_eq_zero
-- name    : GlobalTheory.Pst.SumOneField.wdLin_comp_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:32:37.476742+00:00
-- url     : https://prove2.me/theorems/d881d8b4-6be0-5a2c-990d-1b80449e3d56
-- title:
--   Sum One Field: wd Lin comp eq zero
-- statement:
--   The Sum One Field construction uses the wd Lin comp eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PotSemistableParameterBlockSumEqDirectSum.lean#L134-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PotSemistableParameterBlockSumEqDirectSum.lean#L134-L139

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Definitions.hex_42.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumRepDeRhamIffAndMultiplicityAdd
import Definitions.hex_9b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PotSemistableParameterBlockSumEqDirectSum
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
open Formalism.BasicNotions.Loc GlobalTheory.Pst GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.SumOneField
open Module TensorProduct GlobalTheory.Pst.DpstMap
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ) {K LL : FinExt l}
  {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module ↥LL.1 V₁] [Module ℚ_[l] V₁] [IsScalarTower ℚ_[l] ↥LL.1 V₁]
  [AddCommGroup V₂] [Module ↥LL.1 V₂] [Module ℚ_[l] V₂] [IsScalarTower ℚ_[l] ↥LL.1 V₂]
  [AddCommGroup V₃] [Module ↥LL.1 V₃] [Module ℚ_[l] V₃] [IsScalarTower ℚ_[l] ↥LL.1 V₃]
  {r₁ : Representation ↥LL.1 ↥(GK K) V₁} {r₂ : Representation ↥LL.1 ↥(GK K) V₂}
  {r₃ : Representation ↥LL.1 ↥(GK K) V₃}

theorem GlobalTheory.Pst.SumOneField.wdLin_comp_eq_zero {f : V₁ →ₗ[↥LL.1] V₂} {g : V₂ →ₗ[↥LL.1] V₃} (hf : ∀ x v, f (r₁ x v) = r₂ x (f v))
    (hg : ∀ x v, g (r₂ x v) = r₃ x (g v)) (hgf : g ∘ₗ f = 0) :
    wdLin P ι hg ∘ₗ wdLin P ι hf = 0 := by sorry
