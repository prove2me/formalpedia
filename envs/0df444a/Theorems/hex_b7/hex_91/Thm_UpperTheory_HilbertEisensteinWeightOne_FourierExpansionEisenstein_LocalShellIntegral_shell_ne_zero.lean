-- Prove2me | Theorems.hex_b7.hex_91.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_LocalShellIntegral_shell_ne_zero
-- name    : UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalShellIntegral.shell_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T15:46:57.619544+00:00
-- url     : https://prove2.me/theorems/b791bbe3-026f-52d2-b469-17812ed7df5a
-- title:
--   Local Shell Integral: shell ne zero
-- statement:
--   The Local Shell Integral construction uses the shell ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/QuasiCharConductorLoc.lean#L32-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/QuasiCharConductorLoc.lean#L32-L54

import Definitions.hex_3e.hex_cf.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ArchInt
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_f6.hex_fb.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_QuasiCharConductorLoc
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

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
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

theorem UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.LocalShellIntegral.shell_ne_zero (χ : Kˣ →* ℂˣ) (ψ : AddChar K Circle) (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
    (hχ : Continuous χ) (hr : ¬ IsUnramifiedChar χ) :
    ∫ u in ordShell K (addCharConductor ψ - quasiCharConductor χ), ((χ u : ℂˣ) : ℂ) * (ψ (u : K) : ℂ)
      ∂multHaar K ≠ 0 := by sorry
