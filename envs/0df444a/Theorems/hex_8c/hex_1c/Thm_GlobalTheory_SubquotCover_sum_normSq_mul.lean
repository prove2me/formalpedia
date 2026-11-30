-- Prove2me | Theorems.hex_8c.hex_1c.Thm_GlobalTheory_SubquotCover_sum_normSq_mul
-- name    : GlobalTheory.SubquotCover.sum_normSq_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:59:53.798384+00:00
-- url     : https://prove2.me/theorems/8c1cc541-7d57-52e5-b9d0-0e6eaf0a0e22
-- title:
--   Subquot Cover: sum norm Sq mul
-- statement:
--   The Subquot Cover construction uses the sum norm Sq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoveringRadiusHomSubquotientSublattice.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoveringRadiusHomSubquotientSublattice.lean#L20-L30

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_8a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticePairVolumeBoundsStatement
import Definitions.hex_55.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_QuotientLatticeRealizedIsometricallyStatement
import Definitions.hex_8a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometricRealisationOfSublatticeStatement
import Definitions.hex_ab.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringRadiusHomSubquotientSublattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HN Formalism.HermitianLatticesTheory Matrix NumberField Finset
open GlobalTheory GlobalTheory.SubquotCover

theorem GlobalTheory.SubquotCover.sum_normSq_mul {a b c d : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype d]
    [DecidableEq b] [DecidableEq c]
    (P : Matrix a b ℂ) (M : Matrix b c ℂ) (Q : Matrix c d ℂ) (hP : Pᴴ * P = 1)
    (hQ : Q * Qᴴ = 1) :
    ∑ i, ∑ j, ‖(P * M * Q) i j‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by sorry
