-- Prove2me | Theorems.hex_7e.hex_86.Thm_GlobalTheory_T_hermitianWittFrame_unipotent_le_flag_unipotent
-- name    : GlobalTheory.T.hermitianWittFrame_unipotent_le_flag_unipotent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:11:20.548419+00:00
-- url     : https://prove2.me/theorems/7e8630da-8a71-5735-b6ad-16d5a77f25a4
-- title:
--   T: hermitian Witt Frame unipotent le flag unipotent
-- statement:
--   The T construction uses the hermitian Witt Frame unipotent le flag unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianWittFrameUnipotentLeFlagUnipotentStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianWittFrameUnipotentLeFlagUnipotentStatement.lean#L9-L10

import Mathlib
import Definitions.hex_8c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianWittFrameUnipotentLeFlagUnipotent
import Mathlib
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_8b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTSubmatrixMul
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianWittFrameUnipotentLeFlagUnipotentStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hermitianWittFrame_unipotent_le_flag_unipotent : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y → ∀ (S : Finset (Fin r)) (s : ℕ) (hs : s ≤ r), (∀ i : Fin r, i.val < s ↔ ∃ k ∈ S, i ≤ k) → ∀ d : Fin s → ℕ, (∀ i, d i = (S.filter (· < Fin.castLE hs i)).card) → GlobalTheory.StdPar.unip σ J X S ≤ GlobalTheory.UAut.unipFlag σ J (X.submatrix id (Fin.castLE hs)) d := by sorry
