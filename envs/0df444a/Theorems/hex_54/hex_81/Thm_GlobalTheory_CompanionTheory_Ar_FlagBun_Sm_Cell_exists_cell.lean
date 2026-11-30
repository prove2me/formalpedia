-- Prove2me | Theorems.hex_54.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_exists_cell
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.exists_cell
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:25:59.418862+00:00
-- url     : https://prove2.me/theorems/5481d6ba-d7aa-4f36-a267-7672c17288da
-- title:
--   Cell: exists cell
-- statement:
--   The Cell construction uses the exists cell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameMatricesRegularGeneric.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameMatricesRegularGeneric.lean#L15-L25

import Mathlib
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
import Definitions.hex_c3.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalizedMinorExtendsStatement
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPermNormalizedMinorsStatement
import Definitions.hex_dd.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LuDecompositionOfMinorsStatement
import Definitions.hex_cc.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicIndependentOfAdjoinStatement
import Definitions.hex_81.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationClosureSmoothStatement
import Definitions.hex_d6.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationClosureEqualStatement
import Definitions.hex_27.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameMatricesRegularGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.exists_cell {F : Type} [Field F] (O : Subring F) [IsLocalRing O] {n r : ℕ}
    (A : Matrix (Fin n) (Fin r) F) (N : Matrix (Fin r) (Fin n) F) (hA : ∀ a b, A a b ∈ O)
    (hN : ∀ a b, N a b ∈ O) (hNA : N * A = 1) (Y : Matrix (Fin r) (Fin r) F)
    (hs : ∀ i : Fin r, ∃ J, NormAt O (A * Y) ((i : ℕ) + 1) i.2 J) :
    ∃ w : Equiv.Perm (Fin r), ∀ (k : ℕ) (hk : k ≤ r), NormAt O Y k hk (w ∘ Fin.castLE hk) := by sorry
