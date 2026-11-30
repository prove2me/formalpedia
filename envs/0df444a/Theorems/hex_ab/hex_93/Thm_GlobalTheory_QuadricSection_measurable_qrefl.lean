-- Prove2me | Theorems.hex_ab.hex_93.Thm_GlobalTheory_QuadricSection_measurable_qrefl
-- name    : GlobalTheory.QuadricSection.measurable_qrefl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:42:16.517225+00:00
-- url     : https://prove2.me/theorems/ab93a469-7de4-4943-9d70-8038f5fb1f53
-- title:
--   Quadric Section: measurable qrefl
-- statement:
--   The Quadric Section construction uses the measurable qrefl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsBorelSectionUnitaryOrbitQuadric.lean#L81-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsBorelSectionUnitaryOrbitQuadric.lean#L81-L93

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory GlobalTheory.QuadricSection
variable {n : Type} [Fintype n] [DecidableEq n]
open MeasureTheory Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.QuadricSection.measurable_qrefl (J : Matrix n n ℂ) (x : n → ℂ) (i j : n) :
    Measurable fun y => _root_.GlobalTheory.QuadricSection.qrefl J x y i j := by sorry
