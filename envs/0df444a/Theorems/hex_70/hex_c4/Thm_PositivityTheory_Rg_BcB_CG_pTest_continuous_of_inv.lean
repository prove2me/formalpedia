-- Prove2me | Theorems.hex_70.hex_c4.Thm_PositivityTheory_Rg_BcB_CG_pTest_continuous_of_inv
-- name    : PositivityTheory.Rg.BcB.CG.pTest_continuous_of_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:48:34.680552+00:00
-- url     : https://prove2.me/theorems/70c45c88-0b38-5390-a2f1-cfa5e45a3ec2
-- title:
--   CG: p Test continuous of inv
-- statement:
--   The CG construction uses the p Test continuous of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PTestVeryCuspMulConst.lean#L54-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PTestVeryCuspMulConst.lean#L54-L60

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevel
import Definitions.hex_11.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PTestVeryCuspMulConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}

theorem PositivityTheory.Rg.BcB.CG.pTest_continuous_of_inv {K : Type} [TopologicalSpace K] [Group K] [ContinuousMul K] (ψ : K → ℂ)
    (U : Subgroup K) (hU : IsOpen (U : Set K)) (h : ∀ u ∈ U, ∀ x, ψ (u * x) = ψ x) : Continuous ψ := by sorry
