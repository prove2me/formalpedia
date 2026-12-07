-- Prove2me | Theorems.hex_b2.hex_bb.Thm_PositivityTheory_Rg_BcB_CG_hasCompactSupport_ent
-- name    : PositivityTheory.Rg.BcB.CG.hasCompactSupport_ent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:31:22.805885+00:00
-- url     : https://prove2.me/theorems/b2bb9394-ab2b-5bfe-8fd9-0a542f317bd6
-- title:
--   CG: has Compact Support ent
-- statement:
--   The CG construction uses the has Compact Support ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/MultHasCompactSupport.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/MultHasCompactSupport.lean#L77-L79

import Definitions.hex_ee.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntZero
import Definitions.hex_12.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevelStatement
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {n : ℕ}
variable {M : KMod n}

theorem PositivityTheory.Rg.BcB.CG.hasCompactSupport_ent {X : Type} [TopologicalSpace X] {f : X → (M.V →L[ℂ] M.V)} (hf : HasCompactSupport f)
    (i j : Ix M) : HasCompactSupport fun x => ent M (f x) i j := by sorry
