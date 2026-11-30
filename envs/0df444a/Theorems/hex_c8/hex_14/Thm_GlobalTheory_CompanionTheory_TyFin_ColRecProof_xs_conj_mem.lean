-- Prove2me | Theorems.hex_c8.hex_14.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_xs_conj_mem
-- name    : GlobalTheory.CompanionTheory.TyFin.ColRecProof.xs_conj_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:26:39.770129+00:00
-- url     : https://prove2.me/theorems/c8147000-f8fb-5aab-a78f-70e087efa842
-- title:
--   Col Rec Proof: xs conj mem
-- statement:
--   The Col Rec Proof construction uses the xs conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L230-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L230-L283

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_9c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatementStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_a3.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExchangeStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin
open GlobalTheory.CompanionTheory.TyFin.ColRecProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem GlobalTheory.CompanionTheory.TyFin.ColRecProof.xs_conj_mem {N k a : ℕ} (hb : a + 1 < k) (hk : k < N) (hbk : (⟨a + 1, hb.trans hk⟩ : Fin N) ≠ ⟨k, hk⟩)
    (s : K) (u : GL (Fin N) K) (hu : u ∈ patSet K (Dp N k (a + 1))) :
    xs ⟨a + 1, hb.trans hk⟩ ⟨k, hk⟩ hbk s * u * (xs ⟨a + 1, hb.trans hk⟩ ⟨k, hk⟩ hbk s)⁻¹ ∈
      patSet K (Dp N k (a + 1)) := by sorry
