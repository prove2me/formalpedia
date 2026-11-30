-- Prove2me | Theorems.hex_60.hex_4a.Thm_GlobalTheory_LoopC_FrEx_eq_zero_of_orth_frame
-- name    : GlobalTheory.LoopC.FrEx.eq_zero_of_orth_frame
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:37:10.451513+00:00
-- url     : https://prove2.me/theorems/604a5286-2717-55a6-86fd-74f496d01c6a
-- title:
--   Fr Ex: eq zero of orth frame
-- statement:
--   The Fr Ex construction uses the eq zero of orth frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardExactGramIntegralFrameClassesLe.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardExactGramIntegralFrameClassesLe.lean#L36-L48

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardIntegralFramesFixedLiftLeStatement
import Definitions.hex_2e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSublatticeLiftsModuloFixingUnipotentStatement
import Definitions.hex_72.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardExactGramIntegralFrameClassesLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC GlobalTheory.LoopC.FrEqv
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrEx
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem GlobalTheory.LoopC.FrEx.eq_zero_of_orth_frame (F : LFlag S r T) (F' : LFlag S r T') (b₀ : Fin (r + 1))
    (hd : (((ZhatL F F').submatrix Fin.castSucc id).submatrix id b₀.succAbove).det ≠ 0)
    {x : S.V} (hx : x ∈ Xsp F) (h : ∀ b, S.hT x (frame F' b) = 0) : x = 0 := by sorry
