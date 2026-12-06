-- Prove2me | Theorems.hex_9d.hex_00.Thm_P2M_PositivityTheory_Rg_BcB_CG_ReproL_continuous_toFun__20f1f7ecf2e2
-- name    : P2M_PositivityTheory_Rg_BcB_CG_ReproL_continuous_toFun__20f1f7ecf2e2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:09:38.64823+00:00
-- url     : https://prove2.me/theorems/9d001b06-525d-54a0-a91b-06fc7ab7b647
-- title:
--   P2 M Positivity Theory Rg Bc B CG Repro L continuous to Fun  20f1f7ecf2e2: P2 M Positivity Theory Rg Bc B CG Repro L continuous to Fun  20f1f7ecf2e2
-- statement:
--   The P2 M Positivity Theory Rg Bc B CG Repro L continuous to Fun  20f1f7ecf2e2 construction uses the P2 M Positivity Theory Rg Bc B CG Repro L continuous to Fun  20f1f7ecf2e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PReproB.lean#L273-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PReproB.lean#L273-L289

import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_08.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_72.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L1NormSectionBound
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Definitions.hex_02.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightDerivativeCalculusHolds
import Definitions.hex_c7.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PReproB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.ReproL
open Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_CG_ReproL_continuous_toFun__20f1f7ecf2e2 (W : Submodule ℂ (Kinf E N → ℂ)) (hW : FiniteDimensional ℂ W) (v : InfinitePlace E) :
    Continuous fun p : (Mv W hW v).V × UN N => toFun W v p.1 p.2 := by sorry

alias «PositivityTheory».«Rg».«BcB».«CG».«ReproL».«continuous_toFun₂» := P2M_PositivityTheory_Rg_BcB_CG_ReproL_continuous_toFun__20f1f7ecf2e2
