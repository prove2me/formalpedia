-- Prove2me | Theorems.hex_74.hex_bf.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_Ea_torus
-- name    : GlobalTheory.CompanionTheory.TyFin.ColRecProof.Ea_torus
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:26:13.454907+00:00
-- url     : https://prove2.me/theorems/74bf1c15-b9c7-5123-b73c-e6e40954d3dc
-- title:
--   Col Rec Proof: Ea torus
-- statement:
--   The Col Rec Proof construction uses the Ea torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L420-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L420-L460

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

theorem GlobalTheory.CompanionTheory.TyFin.ColRecProof.Ea_torus {N k a : ℕ} (ha : a < k) (t : Kˣ) :
    (fun i j : Fin N => ((tor a t i : Kˣ) : K) * rowE K N k a i j * (((tor a t j)⁻¹ : Kˣ) : K)) =
      Ea N k a (t : K) := by sorry
