-- Prove2me | Theorems.hex_d3.hex_4e.Thm_GlobalTheory_QuadricSection_qrefl_unitary
-- name    : GlobalTheory.QuadricSection.qrefl_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:51:07.973065+00:00
-- url     : https://prove2.me/theorems/d34e5580-df80-452a-a352-077203fdc781
-- title:
--   Quadric Section: qrefl unitary
-- statement:
--   The Quadric Section construction uses the qrefl unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsBorelSectionUnitaryOrbitQuadric.lean#L41-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsBorelSectionUnitaryOrbitQuadric.lean#L41-L77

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

theorem GlobalTheory.QuadricSection.qrefl_unitary (J : Matrix n n ℂ) (hJ : Jᴴ = J) (x y : n → ℂ)
    (hxy : star x ⬝ᵥ (J *ᵥ x) = star y ⬝ᵥ (J *ᵥ y))
    (hc : _root_.GlobalTheory.QuadricSection.coef J x y ≠ 0) :
    (_root_.GlobalTheory.QuadricSection.qrefl J x y)ᴴ * J * _root_.GlobalTheory.QuadricSection.qrefl J x y = J := by sorry
