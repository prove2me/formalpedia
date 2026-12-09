-- Prove2me | Theorems.hex_cf.hex_d8.Thm_GlobalTheory_LocFrame_posAt_rTrans
-- name    : GlobalTheory.LocFrame.posAt_rTrans
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:48:46.51028+00:00
-- url     : https://prove2.me/theorems/cfd86a88-76e9-5135-9403-0c92dd91a608
-- title:
--   Loc Frame: pos At r Trans
-- statement:
--   The Loc Frame construction uses the pos At r Trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/PositionOneOfUnique.lean#L266-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/PositionOneOfUnique.lean#L266-L272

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
import Definitions.hex_f0.hex_05.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PositionOneOfUnique
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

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
open GlobalTheory.RootEx (N colE rowE IsNEquiv)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (schT schM)
variable (V : HSp D) {S : Finset (HeightOneSpectrum (𝓞 D.host.F))} (τ : ∀ v : S, D.host.E →ₐ[D.host.F] Fv D.host.F v)
variable {n : Type} [Fintype n] [DecidableEq n] {c : ℕ} (β : ∀ v : S, LatFrame (Fv D.host.F v) (n ⊕ Fin c) (Fin V.rank))
  (ν : ∀ v : S, Measure (Fv D.host.F v))
variable {V} {U : Submodule ℂ (GA D V → ℂ)} (hU : IsFinStable V U)

theorem GlobalTheory.LocFrame.posAt_rTrans (p q : S → ℕ) (l : (GA D V → ℂ) → ℂ) {x : GA D V}
    (hx : ∀ v : S, GlobalTheory.AdelicU.proj D.sp.cm.sig V.gram v x = 1) (F : GA D V → ℂ) :
    posAt V τ β ν p q l (rTrans x F) = posAt V τ β ν p q (fun F => l (rTrans x F)) F := by sorry
