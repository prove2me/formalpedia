-- Prove2me | Theorems.hex_57.hex_dc.Thm_GlobalTheory_CompanionTheory_IwJac_FiltTop_mem_KO_of_int
-- name    : GlobalTheory.CompanionTheory.IwJac.FiltTop.mem_KO_of_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:31:40.197052+00:00
-- url     : https://prove2.me/theorems/57dcdb68-5441-5010-9604-0939223636b8
-- title:
--   Filt Top: mem KO of int
-- statement:
--   The Filt Top construction uses the mem KO of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationEqConjNilpotentIntegral.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiltrationEqConjNilpotentIntegral.lean#L36-L48

import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_6f.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationEqConjNilpotentIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac GlobalTheory.CompanionTheory.IwJac.FiltTop
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem GlobalTheory.CompanionTheory.IwJac.FiltTop.mem_KO_of_int {g : GL (Fin n) k}
    (h1 : ∀ i j, valuation k ((g : Matrix (Fin n) (Fin n) k) i j) ≤ 1)
    (h2 : ∀ i j, valuation k (((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) i j) ≤ 1) :
    g ∈ GlobalTheory.SplitWeil.KO k (Fin n) := by sorry
