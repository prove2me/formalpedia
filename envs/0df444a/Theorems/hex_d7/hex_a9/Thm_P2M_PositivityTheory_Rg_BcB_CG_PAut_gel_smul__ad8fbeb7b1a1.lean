-- Prove2me | Theorems.hex_d7.hex_a9.Thm_P2M_PositivityTheory_Rg_BcB_CG_PAut_gel_smul__ad8fbeb7b1a1
-- name    : P2M_PositivityTheory_Rg_BcB_CG_PAut_gel_smul__ad8fbeb7b1a1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:48:41.555289+00:00
-- url     : https://prove2.me/theorems/d7a946a5-f7b2-5bfb-8f40-1b3c6eebb655
-- title:
--   P2 M Positivity Theory Rg Bc B CG PAut gel smul  ad8fbeb7b1a1: P2 M Positivity Theory Rg Bc B CG PAut gel smul  ad8fbeb7b1a1
-- statement:
--   The P2 M Positivity Theory Rg Bc B CG PAut gel smul  ad8fbeb7b1a1 construction uses the P2 M Positivity Theory Rg Bc B CG PAut gel smul  ad8fbeb7b1a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PFinInvMulInfGL.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PFinInvMulInfGL.lean#L41-L42

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_08.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
import Definitions.hex_65.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActsByScalarOnEigenformsStatement
import Definitions.hex_d3.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjugateRationalEntriesBounded
import Definitions.hex_71.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PFinInvMulInfGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH TypeH)
open PositivityTheory.RgBcC.Bridge (along BridgeSt)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.PAut
variable {n : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_CG_PAut_gel_smul__ad8fbeb7b1a1 (c : ℂ) (s : Bool) (m : ℕ) (F : Mat n → ℂ) : gel s m (c • F) = c • gel s m F := by sorry

alias «PositivityTheory».«Rg».«BcB».«CG».«PAut».«gel_smul'» := P2M_PositivityTheory_Rg_BcB_CG_PAut_gel_smul__ad8fbeb7b1a1
