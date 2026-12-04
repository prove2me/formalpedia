-- Prove2me | Theorems.hex_59.hex_27.Thm_P2M_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_continuous_infGL__ebf050c12ee7
-- name    : P2M_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_continuous_infGL__ebf050c12ee7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:34.52475+00:00
-- url     : https://prove2.me/theorems/59273057-4425-5e54-a5ec-29257b31b63f
-- title:
--   P2 M Positivity Theory Rg Bc B CG Smooth Integrals continuous inf GL  ebf050c12ee7: P2 M Positivity Theory Rg Bc B CG Smooth Integrals continuous inf GL  ebf050c12ee7
-- statement:
--   The P2 M Positivity Theory Rg Bc B CG Smooth Integrals continuous inf GL  ebf050c12ee7 construction uses the P2 M Positivity Theory Rg Bc B CG Smooth Integrals continuous inf GL  ebf050c12ee7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PSmoothB.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PSmoothB.lean#L29-L31

import Definitions.hex_f1.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSmoothA
import Definitions.hex_50.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_VeryCuspZero
import Definitions.hex_da.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnInvReal
import Definitions.hex_42.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSmoothB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology Metric Set
open GlobalTheory.CuspRep
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.SmoothIntegrals
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_continuous_infGL__ebf050c12ee7 : Continuous (infGL E n) := by sorry

alias «PositivityTheory».«Rg».«BcB».«CG».«SmoothIntegrals».«continuous_infGL₀» := P2M_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_continuous_infGL__ebf050c12ee7
