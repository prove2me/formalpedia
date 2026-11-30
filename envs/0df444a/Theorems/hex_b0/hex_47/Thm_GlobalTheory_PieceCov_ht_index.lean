-- Prove2me | Theorems.hex_b0.hex_47.Thm_GlobalTheory_PieceCov_ht_index
-- name    : GlobalTheory.PieceCov.ht_index
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:16:54.007862+00:00
-- url     : https://prove2.me/theorems/b047ca85-068b-5015-b73e-4319fc369999
-- title:
--   Piece Cov: ht index
-- statement:
--   The Piece Cov construction uses the ht index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HeightFlagPieceTriangularFrame.lean#L113-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HeightFlagPieceTriangularFrame.lean#L113-L145

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_0f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsNeZeroForallNormLeOfCovolumeLe
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_1b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HeightFlagPieceTriangularFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.PieceCov
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.PieceCov.ht_index [StarRing E] [IsTotallyComplex E] {ι : Type} [Fintype ι] {n : ℕ} {φ : ι → E →+* ℂ}
    {P : ι → Matrix (Fin n) (Fin n) ℂ} {X : InfinitePlace E → Matrix (Fin n) (Fin n) ℂ}
    (h : PlaceMatch φ P X) (hP : ∀ v, IsUnit (P v)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : κ → Fin n → E) (he : LinearIndependent E e) (L : Submodule (𝓞 E) (Fin n → E)) (hL : L.FG)
    (hle : ∀ a, e a ∈ L) (hsp : Submodule.span E (L : Set (Fin n → E)) = Submodule.span E (Set.range e)) :
    Formalism.HN.ht (Pi.basisFun E (Fin n)) X L *
              ((Submodule.span (𝓞 E) (Set.range e)).toAddSubgroup.relIndex L.toAddSubgroup : ℝ) =
      ∏ v, ((cm (φ v) (P v) e)ᴴ * cm (φ v) (P v) e).det.re ∧
    (Submodule.span (𝓞 E) (Set.range e)).toAddSubgroup.relIndex L.toAddSubgroup ≠ 0 := by sorry
