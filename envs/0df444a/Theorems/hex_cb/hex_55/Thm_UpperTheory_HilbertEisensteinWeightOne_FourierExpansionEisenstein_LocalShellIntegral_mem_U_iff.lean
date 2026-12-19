-- Prove2me | Theorems.hex_cb.hex_55.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_LocalShellIntegral_mem_U_iff
-- name    : UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalShellIntegral.mem_U_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T15:27:00.448071+00:00
-- url     : https://prove2.me/theorems/cb55cb57-c55b-5093-9aa1-e070b9ba6be5
-- title:
--   Local Shell Integral: mem U iff
-- statement:
--   The Local Shell Integral construction uses the mem U iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/QuasiCharConductorLoc.lean#L70-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/QuasiCharConductorLoc.lean#L70-L94

import Definitions.hex_3e.hex_cf.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ArchInt
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_f6.hex_fb.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_QuasiCharConductorLoc
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_a6.hex_23.Thm_PI_StabSplit_mem_U_iff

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
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published GroundTheory.LocalField
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalShellIntegral
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalShellIntegral.mem_U_iff (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) (x : (w.adicCompletion F)ˣ) :
    x ∈ unitFiltrationUnits (w.adicCompletion F) n ↔
      IsUnitAt w x ∧ Valued.v ((x : w.adicCompletion F) - 1) ≤ WithZero.exp (-(n : ℤ)) := by sorry
