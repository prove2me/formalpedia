-- Prove2me | Theorems.hex_a6.hex_94.Thm_P2M_GlobalTheory_SymNorm_mul_single_mul__8dadf5cde76b
-- name    : P2M_GlobalTheory_SymNorm_mul_single_mul__8dadf5cde76b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:51:00.586427+00:00
-- url     : https://prove2.me/theorems/a6941174-3cd2-47e7-b0d1-de87c98efb79
-- title:
--   P2 M Global Theory Sym Norm mul single mul  8dadf5cde76b: P2 M Global Theory Sym Norm mul single mul  8dadf5cde76b
-- statement:
--   The P2 M Global Theory Sym Norm mul single mul  8dadf5cde76b construction uses the P2 M Global Theory Sym Norm mul single mul  8dadf5cde76b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L122-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L122-L138

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_0f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserUnipSymCharPattern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.SymNorm
variable {k : Type} [Field k] {n : ℕ}

theorem P2M_GlobalTheory_SymNorm_mul_single_mul__8dadf5cde76b (X Y : Matrix (Fin n) (Fin n) k) (p q i j : Fin n) (s : k) :
    (X * single p q s * Y) i j = X i p * s * Y q j := by sorry

alias «GlobalTheory».«SymNorm».«mul_single_mul'» := P2M_GlobalTheory_SymNorm_mul_single_mul__8dadf5cde76b
