-- Prove2me | Theorems.hex_7a.hex_f7.Thm_PositivityTheory_Rg_BcB_CG_pTest_prod_finGL
-- name    : PositivityTheory.Rg.BcB.CG.pTest_prod_finGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:51:30.53882+00:00
-- url     : https://prove2.me/theorems/7af72bdf-b425-57f4-8127-b1647b55380a
-- title:
--   CG: p Test prod fin GL
-- statement:
--   The CG construction uses the p Test prod fin GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PTestVeryCuspMulConst.lean#L215-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PTestVeryCuspMulConst.lean#L215-L218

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

theorem PositivityTheory.Rg.BcB.CG.pTest_prod_finGL (f : InfinitePlace E → G n → ℂ) (u : GL (Fin n) (Af E)) (x : GA E n) :
    (∏ v, f v (gInf v (finGL E n u * x))) = ∏ v, f v (gInf v x) ∧
      (∏ v, f v (gInf v (x * finGL E n u))) = ∏ v, f v (gInf v x) := by sorry
