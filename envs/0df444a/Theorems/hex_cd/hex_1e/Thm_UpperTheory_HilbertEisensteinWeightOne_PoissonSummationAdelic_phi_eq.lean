-- Prove2me | Theorems.hex_cd.hex_1e.Thm_UpperTheory_HilbertEisensteinWeightOne_PoissonSummationAdelic_phi_eq
-- name    : UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic.phi_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T14:47:39.563273+00:00
-- url     : https://prove2.me/theorems/cd1e5d88-201e-50ca-866c-59d226454ffa
-- title:
--   Poisson Summation Adelic: phi eq
-- statement:
--   The Poisson Summation Adelic construction uses the phi eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/PoissonSummationHolds.lean#L62-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/PoissonSummationHolds.lean#L62-L77

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_13.hex_39.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_IsProbabilityMeasureComplexPart
import Definitions.hex_3e.hex_3b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_ToRHomeomorphMixedSpace
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Definitions.hex_49.hex_50.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_PoissonSummationHolds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_0b.hex_cd.Thm_Formalism_GM_FockB_phi_eq
import Theorems.hex_b1.hex_42.Thm_Formalism_L2_Indef_IndefLink2_toR
import Theorems.hex_a5.hex_1a.Thm_Formalism_L2_SG_Pf_GoodS_phi_eq
import Theorems.hex_de.hex_05.Thm_PI_TwistedEisensteinNonvanishing_W_phi_eq
import Theorems.hex_6c.hex_06.Thm_PI_UnitaryGroupMassFormula_LCG_phi_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open NumberField.mixedEmbedding MeasureTheory GroundTheory.Global GroundTheory.Automorphic.Adele2 UpperTheory.V.Sd UpperTheory.V.Published
open scoped Matrix Classical NumberField.AdeleRing nonZeroDivisors
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic
variable {F : Type} [Field F] [NumberField F]
variable [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic.phi_eq {c : HeightOneSpectrum (𝓞 F) → ℕ} (hc : {w | c w ≠ 0}.Finite)
    (φ : SchwartzMap (Fin 2 → mixedSpace F) ℂ) (hφ : ∀ u, φ u = arch (toR F (u 0)) (toR F (u 1))) :
    Phi c = schwartzBruhatTensor2 φ (gFin c) := by sorry
