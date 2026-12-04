-- Prove2me | Theorems.hex_4b.hex_59.Thm_GlobalTheory_MixedTerm_IsoDeriv_isoPart_lineAt
-- name    : GlobalTheory.MixedTerm.IsoDeriv.isoPart_lineAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:44:52.828584+00:00
-- url     : https://prove2.me/theorems/4b599924-df3f-5519-817b-1a184c8a51cf
-- title:
--   Iso Deriv: iso Part line At
-- statement:
--   The Iso Deriv construction uses the iso Part line At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelTermDerivativeIsotropicDirection.lean#L21-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MixedModelTermDerivativeIsotropicDirection.lean#L21-L50

import Mathlib
import Definitions.hex_c8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerAlong
import Definitions.hex_0e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTermHeisenbergIsotropicCharacterStatement
import Definitions.hex_36.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelHeisenbergPhaseEqCexpRealPointsStatement
import Definitions.hex_27.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTermLinearThetaFunctions
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_f8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaNormSqSumHeisenbergTranslatesDistinctChars
import Definitions.hex_6c.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTermDerivativeIsotropicDirection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.MixedTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixedTerm GlobalTheory.MixedTerm.IsoDeriv
variable {D : D7} {θ : InfFam D}

theorem GlobalTheory.MixedTerm.IsoDeriv.isoPart_lineAt (hθ : IsInfFam θ) (V W : HSp D) {r : ℕ} (C : Matrix (Fin V.rank) (Fin r) D.host.E)
    (τ : D.what₂.Tau) (z : Matrix (Fin W.rank) (Fin r) ℂ) (t : ℝ) :
    isoPart V W C (lineAt θ τ z t) = lineAt θ τ (dirAt V W C τ z) t := by sorry
