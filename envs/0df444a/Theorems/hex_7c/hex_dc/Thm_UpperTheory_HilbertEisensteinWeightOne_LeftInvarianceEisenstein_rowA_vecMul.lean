-- Prove2me | Theorems.hex_7c.hex_dc.Thm_UpperTheory_HilbertEisensteinWeightOne_LeftInvarianceEisenstein_rowA_vecMul
-- name    : UpperTheory.HilbertEisensteinWeightOne.LeftInvarianceEisenstein.rowA_vecMul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T15:07:08.589659+00:00
-- url     : https://prove2.me/theorems/7cdc2cf2-c833-5d76-b427-da8b854e17ab
-- title:
--   Left Invariance Eisenstein: row A vec Mul
-- statement:
--   The Left Invariance Eisenstein construction uses the row A vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/LeftInvarianceHolds.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/LeftInvarianceHolds.lean#L16-L20

import Definitions.hex_0c.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SSmooth
import Definitions.hex_b8.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_LeftInvarianceHolds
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
open UpperTheory UpperTheory.HilbertEisensteinWeightOne
open UpperTheory.HilbertEisensteinWeightOne.LeftInvarianceEisenstein
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.HilbertEisensteinWeightOne.LeftInvarianceEisenstein.rowA_vecMul (ξ : Fin 2 → F) (γ : GL (Fin 2) F) :
    rowA ξ ᵥ* ((ratGL F 2 γ : GA F 2) : Matrix (Fin 2) (Fin 2) (Ad F)) =
      rowA (ξ ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)) := by sorry
