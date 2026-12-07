-- Prove2me | Theorems.hex_c1.hex_dc.Thm_GlobalTheory_AdSpan_ConjHol_holUpTo_of_lowKilled
-- name    : GlobalTheory.AdSpan.ConjHol.holUpTo_of_lowKilled
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T21:17:57.078478+00:00
-- url     : https://prove2.me/theorems/c1dcca73-98f6-536c-af17-e554843c883d
-- title:
--   Conj Hol: hol Up To of low Killed
-- statement:
--   The Conj Hol construction uses the hol Up To of low Killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HolomorphicUpToFactorOfLoweringKilledTorusWeight.lean#L25-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HolomorphicUpToFactorOfLoweringKilledTorusWeight.lean#L25-L124

import Mathlib
import Definitions.hex_34.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ApplyMulTorProd
import Definitions.hex_70.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionTorusEquivariantOrthonormalFramesStatement
import Definitions.hex_f0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativStatement
import Definitions.hex_b1.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateModelUnitFramesEqMovedOrthonormalFramesStatement
import Definitions.hex_49.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactTorusProductRealPlacesSpecStatement
import Definitions.hex_6e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceDeterminantPowerMulNeZeroExpStatement
import Definitions.hex_cd.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceDeterminantPowerMulCompactTorusElementStatement
import Definitions.hex_95.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjFrameToRealLieAlgebraSpecStatement
import Definitions.hex_49.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FderivConjFrameToRealLieLoweringOperatorEqZeroStatement
import Definitions.hex_fb.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedTraceConjFrameToRealLieLoweringOperatorStatement
import Definitions.hex_fe.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HolomorphicUpToFactorOfLoweringKilledTorusWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdSpan GlobalTheory.AdSpan.ConjHol
open GlobalTheory.HolRead

theorem GlobalTheory.AdSpan.ConjHol.holUpTo_of_lowKilled : ∀ (D : D7) (S T : HSp D) (C : Ctx S T) (B : C.Bas), C.IsB B → ∀ (la : Wt C.X.Ψ T.rank) (m : D.what₂.Tau → ℤ) (φ : GA D T → ℂ), LowKilled C.θ T B φ → (∀ (ρ : D.what₂.Tau) (t : Fin T.rank → ℝ) (g : GA D T), φ (g * torAt C.θ T B ρ t) = cexp (((∑ a, ((m ρ - la (C.m.e ρ) a : ℤ) : ℝ) * t a : ℝ) : ℂ) * I) * φ g) → HolUpTo C B la (detPow C.θ T m) φ := by sorry
