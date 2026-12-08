-- Prove2me | Theorems.hex_72.hex_b4.Thm_GlobalTheory_AdSpan_ReVec_L_thetaAt
-- name    : GlobalTheory.AdSpan.ReVec.L_thetaAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T22:13:28.499202+00:00
-- url     : https://prove2.me/theorems/72b4bffb-099b-526d-a7bd-ba4ebb579c9a
-- title:
--   Re Vec: L theta At
-- statement:
--   The Re Vec construction uses the L theta At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ReframeVacuumAndLiftVector.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ReframeVacuumAndLiftVector.lean#L35-L35

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapAFrPMulFrPinv
import Definitions.hex_be.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticFormOnHomsReframeHomMatrixStatement
import Definitions.hex_92.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameAdjointMapReframedHermitianSpaceStatement
import Definitions.hex_8e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedLatticeReframeHomMatrixIffStatement
import Definitions.hex_27.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSmoothThetaFunctionReframeFunctionOnHomsStatement
import Definitions.hex_b3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacuumAtReframeFunctionOnHomsStatement
import Definitions.hex_4c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReframeFunctionOnHomsNormOneCovolumeOneStatement
import Definitions.hex_71.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaAtSplitPlaceReframeStatement
import Definitions.hex_9f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFrameFrameChangeInverseGLMulStatement
import Definitions.hex_3d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReframeVacuumAndLiftVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open GlobalTheory.AdSpan.ReVec
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdSpan GlobalTheory.AdSpan.ReVec

theorem GlobalTheory.AdSpan.ReVec.L_thetaAt : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V) (e : AE D) (Λ : AddSubgroup (WO S T)) (Λ' : AddSubgroup (WO (reS S b) T)) (c : ℂ) (f₀ Φ f : WO S T → ℂ), (∀ x y : WO (reS S b) T, symplO (reS S b) T x y = symplO S T (reW S T b x) (reW S T b y)) → (∀ u, u ∈ Λ' ↔ reW S T b u ∈ Λ) → IsThetaAt ψ (symplO S T) (heisO ψ S T) e Λ c f₀ Φ f → IsThetaAt ψ (symplO (reS S b) T) (heisO ψ (reS S b) T) e Λ' c (reF S T b f₀) (fun x => Φ (reW S T b x)) (reF S T b f) := by sorry
