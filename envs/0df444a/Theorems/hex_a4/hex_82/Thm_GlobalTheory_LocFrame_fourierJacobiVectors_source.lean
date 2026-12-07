-- Prove2me | Theorems.hex_a4.hex_82.Thm_GlobalTheory_LocFrame_fourierJacobiVectors_source
-- name    : GlobalTheory.LocFrame.fourierJacobiVectors_source
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T20:54:28.012351+00:00
-- url     : https://prove2.me/theorems/a482acb8-fdea-52c1-af86-369381b7e32b
-- title:
--   Loc Frame: fourier Jacobi Vectors source
-- statement:
--   The Loc Frame construction uses the fourier Jacobi Vectors source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsHermitianAuxiliaryVectorSystemBesselVectors.lean#L905-L909
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/IsHermitianAuxiliaryVectorSystemBesselVectors.lean#L905-L909

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_56.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FourierJacobiAverage
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_b1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExDownExUpAndExUpExDown
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_13.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemLevelFunOfIsAutFun
import Definitions.hex_e6.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsHermitianAuxiliaryVectorSystemBesselVectors
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil
open GlobalTheory.AdelicU (splitProj compFin splitEquiv splitEquivIn splitHom isCMExt_host)
open GlobalTheory.EmbChart (tensAt atPlace idem)
open GlobalTheory.StepData (LatFrame reGL)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocFrame
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
open GlobalTheory.RootEx (N)
open Finset (range)
variable {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
variable {V X : HSp D} {τ : D.host.E →ₐ[D.host.F] Fv D.host.F v}
  {jX : Matrix (Fin V.rank) (Fin X.rank) D.host.E} {a : ℕ → Fin V.rank → D.host.E}
  {γ : LatFrame (Fv D.host.F v) n (Fin X.rank)} {β : LatFrame (Fv D.host.F v) (n ⊕ Fin c) (Fin V.rank)}
  {κ t : ℕ → Fv D.host.F v} {ψ : AddChar (AF D.host.F) ℂ} (hψ : ∀ x, ‖ψ x‖ = 1) {θ : Fv D.host.F v}
  {U : Subgroup (GL (n ⊕ Fin c) (Fv D.host.F v))} {χ : GA D V → ℂ}
variable {V₀ A L L' : HSp D} {ρ : ℕ} (d : HypDec V V₀ ρ) (o : OrthDec V₀ A L) {ζ : Fin L.rank → D.host.E}
variable {γ : LatFrame (Fv D.host.F v) n (Fin V₀.rank)}

theorem GlobalTheory.LocFrame.fourierJacobiVectors_source (i : ℕ) : fourierJacobiVectors (srcDec d) i = (if i < ρ then D.host.xi0 else -D.host.xi0⁻¹) • fourierJacobiVectors d i := by sorry
