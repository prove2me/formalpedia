-- Prove2me | Theorems.hex_b6.hex_b0.Thm_GlobalTheory_OrthoLattice_hasOrtho
-- name    : GlobalTheory.OrthoLattice.hasOrtho
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:08:26.727547+00:00
-- url     : https://prove2.me/theorems/b6b005f1-a0f4-572f-a9cc-83663ff9f4f5
-- title:
--   Ortho Lattice: has Ortho
-- statement:
--   The Ortho Lattice construction uses the has Ortho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCMFieldOfStar.lean#L63-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCMFieldOfStar.lean#L63-L89

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_a3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LandherrHasse
import Definitions.hex_c6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusMassSignature
import Definitions.hex_1f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCMFieldOfStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.DegCnt
open GlobalTheory GlobalTheory.OrthoLattice

theorem GlobalTheory.OrthoLattice.hasOrtho : ∀ (K : Type) [Field K] [NumberField K] [StarRing K],
    Formalism.HermitianLatticesTheory.IsCMUnram K → HasOrtho K := by sorry
