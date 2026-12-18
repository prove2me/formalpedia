-- Prove2me | Theorems.hex_6d.hex_9d.Thm_GlobalTheory_LawCoord_evA_X
-- name    : GlobalTheory.LawCoord.evA_X
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T02:05:34.602067+00:00
-- url     : https://prove2.me/theorems/6d9d76fd-760f-5b9b-a42e-a8c3b8b43424
-- title:
--   Law Coord: ev A X
-- statement:
--   The Law Coord construction uses the ev A X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectedPDivGroupFormalLawCoordinates.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectedPDivGroupFormalLawCoordinates.lean#L12-L18

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_5d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedChartEvalSquareVariablesSwapConstantStatement
import Definitions.hex_6f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSquareCoordinatesPresentLevelsStatement
import Definitions.hex_bb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentEvalCommutesSubstAndAlgebraMapStatement
import Definitions.hex_7d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupFormalLawCoordinates
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_f1.hex_0f.Thm_GlobalTheory_Katz_evA_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.LawCoord

theorem GlobalTheory.LawCoord.evA_X {k : Type} [CommRing k] {σ : Type} [Finite σ] {A : Type} [CommRing A] [Algebra k A]
    (x : σ → A) (hx : ∀ i, IsNilpotent (x i)) (i : σ) : evA k x hx (X i) = x i := by sorry
