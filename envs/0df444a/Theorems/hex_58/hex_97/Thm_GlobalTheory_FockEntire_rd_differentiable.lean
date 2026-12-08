-- Prove2me | Theorems.hex_58.hex_97.Thm_GlobalTheory_FockEntire_rd_differentiable
-- name    : GlobalTheory.FockEntire.rd_differentiable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:32:36.907613+00:00
-- url     : https://prove2.me/theorems/5897a91c-b288-5b0f-a305-3f357d3a70b2
-- title:
--   Fock Entire: rd differentiable
-- statement:
--   The Fock Entire construction uses the rd differentiable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockGaussianReadingDifferentiable.lean#L107-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockGaussianReadingDifferentiable.lean#L107-L152

import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPoint
import Definitions.hex_b9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FockVacuumAnnihilationEquationRealCoordinates
import Definitions.hex_e7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationPreservesFockVectorsTwoFrames
import Definitions.hex_2b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumRealRestrictionGaussianEntire
import Definitions.hex_c9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticFormFockMatrixEqNegSumImRealPlacesStatement
import Definitions.hex_25.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergTranslateFockVacuumCauchyRiemannStatement
import Definitions.hex_e5.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockGaussianReadingDifferentiable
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
variable {D : D7}

theorem GlobalTheory.FockEntire.rd_differentiable : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (σ : (D.what₂.Tau → ℂ) →+ AE D),
    IsStdChar D ψ (-1) → GlobalTheory.FockCompare.Chart θ σ → ∀ (S T : HSp D) (A : GlobalTheory.ChainFr.Fr S) (B : GlobalTheory.ChainFr.Fr T)
    (f : WO S T → ℂ), GlobalTheory.ChainFr.IsVacF ψ θ A B f → ∀ x, Differentiable ℂ (rd ψ σ A B f x) := by sorry
