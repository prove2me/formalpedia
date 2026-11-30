-- Prove2me | Theorems.hex_58.hex_35.Thm_GlobalTheory_KummerEisensteinGalois_UnitPiece_ffPos_eq
-- name    : GlobalTheory.KummerEisensteinGalois.UnitPiece.ffPos_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:24:30.631699+00:00
-- url     : https://prove2.me/theorems/583581f7-07a0-5544-9146-8e34d1084a23
-- title:
--   Unit Piece: ff Pos eq
-- statement:
--   The Unit Piece construction uses the ff Pos eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefPosEqZero.lean#L31-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefPosEqZero.lean#L31-L42

import Mathlib
import Definitions.hex_f5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveCharDoubleSumPrimePowEvalStatement
import Definitions.hex_df.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefPosEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UnitPiece
variable {K : Type} [Field K] [CharZero K]

theorem GlobalTheory.KummerEisensteinGalois.UnitPiece.ffPos_eq (N p m k : ℕ) (ψ : DirichletCharacter K (p ^ m)) (x t : ℤ) (ζ : K) (n : ℕ) :
    ffPos N p m k ψ x t ζ false n = ∑ q ∈ (n : ℤ).divisorsAntidiag,
      if ¬ (p : ℤ) ∣ q.1 ∧ ¬ (p : ℤ) ∣ q.2 then
        (q.2.sign : K) * (ψ (q.1 : ZMod (p ^ m)) * (q.1 : K) ^ (k - 2) * (ζ ^ (p ^ m)) ^ (x * t * q.2)) else 0 := by sorry
