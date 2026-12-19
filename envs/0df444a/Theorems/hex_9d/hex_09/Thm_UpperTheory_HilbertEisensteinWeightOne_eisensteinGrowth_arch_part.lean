-- Prove2me | Theorems.hex_9d.hex_09.Thm_UpperTheory_HilbertEisensteinWeightOne_eisensteinGrowth_arch_part
-- name    : UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth.arch_part
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T16:00:27.65752+00:00
-- url     : https://prove2.me/theorems/9d09922f-2f14-5d54-a56d-2ec5bb8b1756
-- title:
--   eisenstein Growth: arch part
-- statement:
--   The eisenstein Growth construction uses the arch part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/EisensteinGrowth.lean#L15-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/EisensteinGrowth.lean#L15-L62

import Definitions.hex_da.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_AbsPInfModuleSection
import Definitions.hex_ba.hex_38.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_PFinInvModuleSectionMul
import Definitions.hex_f4.hex_27.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_EisensteinGrowth
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_f4.hex_9d.Thm_PI_SzCt_UnitaryGroupMassFormula_rowA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.eisensteinGrowth.arch_part (ξ : Fin 2 → F) (z : Ideles F) (M M' : Matrix (Fin 2) (Fin 2) (Ad F)) (hM : M * M' = 1)
    (p : InfinitePlace F) (j : Fin 2) :
    |sig p (ξ j)| ≤ max |UpperTheory.V.TR.pInf F ((rowA ξ ᵥ* ((z : Ad F) • M)) 0) p|
        |UpperTheory.V.TR.pInf F ((rowA ξ ᵥ* ((z : Ad F) • M)) 1) p| *
      |UpperTheory.V.TR.pInf F ((z⁻¹ : Ideles F) : Ad F) p| * mn M' := by sorry
