-- Prove2me | Theorems.hex_60.hex_6c.Thm_PositivityTheory_Rg_BcB_CG_GelP_Epow_clm
-- name    : PositivityTheory.Rg.BcB.CG.GelP.Epow_clm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:52:05.438524+00:00
-- url     : https://prove2.me/theorems/606ce188-928d-570a-88f6-ff84ebbaed6a
-- title:
--   Gel P: Epow clm
-- statement:
--   The Gel P construction uses the Epow clm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/KernelDerivativeFarZero.lean#L192-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/KernelDerivativeFarZero.lean#L192-L203

import Definitions.hex_92.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableG
import Definitions.hex_ef.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHoldStatement
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Definitions.hex_64.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelActionEquivariantStatement
import Definitions.hex_f6.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeCalculusHoldsStatement
import Definitions.hex_35.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_KernelDerivativeFarZero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b8.hex_8a.Thm_GlobalTheory_CompanionTheory_WaveK_Word_Epow_clm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.GelP
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem PositivityTheory.Rg.BcB.CG.GelP.Epow_clm (T : V →L[ℂ] W) (s : Bool) {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) (m : ℕ) :
    ∀ a b : Fin n, Set.EqOn (Epow s m a b fun x => T (f x)) (fun x => T (Epow s m a b f x)) (GLs n) := by sorry
