-- Prove2me | Theorems.hex_8d.hex_08.Thm_GlobalTheory_FockEntire_gauss_w_cr
-- name    : GlobalTheory.FockEntire.gauss_w_cr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:32:25.299331+00:00
-- url     : https://prove2.me/theorems/8d0883ab-0275-58c8-9c92-d3f451edcb2b
-- title:
--   Fock Entire: gauss w cr
-- statement:
--   The Fock Entire construction uses the gauss w cr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockGaussianReadingDifferentiable.lean#L18-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockGaussianReadingDifferentiable.lean#L18-L60

import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPoint
import Definitions.hex_b9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FockVacuumAnnihilationEquationRealCoordinates
import Definitions.hex_e7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationPreservesFockVectorsTwoFrames
import Definitions.hex_2b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumRealRestrictionGaussianEntire
import Definitions.hex_c9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticFormFockMatrixEqNegSumImRealPlacesStatement
import Definitions.hex_25.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergTranslateFockVacuumCauchyRiemannStatement
import Definitions.hex_e5.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockGaussianReadingDifferentiable
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
noncomputable section
open GlobalTheory GlobalTheory.FockEntire
open GlobalTheory.FockCompare

theorem GlobalTheory.FockEntire.gauss_w_cr {ι : Type} [Fintype ι] {a b : ℕ} (c : ι → ℝ) :
    Differentiable ℝ (fun Z : VCx ι a b => ((Real.exp (gq c Z / 2) : ℝ) : ℂ)) ∧
    ∀ Z Y : VCx ι a b, fderiv ℝ (fun Z : VCx ι a b => ((Real.exp (gq c Z / 2) : ℝ) : ℂ)) Z Y +
        Complex.I * fderiv ℝ (fun Z : VCx ι a b => ((Real.exp (gq c Z / 2) : ℝ) : ℂ)) Z (Complex.I • Y) =
      (∑ τ, ∑ i, ∑ j, (c τ : ℂ) * Z τ i j * conj (Y τ i j)) * ((Real.exp (gq c Z / 2) : ℝ) : ℂ) := by sorry
