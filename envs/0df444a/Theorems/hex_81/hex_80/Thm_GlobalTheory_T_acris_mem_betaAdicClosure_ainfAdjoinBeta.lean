-- Prove2me | Theorems.hex_81.hex_80.Thm_GlobalTheory_T_acris_mem_betaAdicClosure_ainfAdjoinBeta
-- name    : GlobalTheory.T.acris_mem_betaAdicClosure_ainfAdjoinBeta
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:39:55.605542+00:00
-- url     : https://prove2.me/theorems/8180b487-2fa3-58c3-ad6a-b0c57c1e1a3e
-- title:
--   T: acris mem beta Adic Closure ainf Adjoin Beta
-- statement:
--   The T construction uses the acris mem beta Adic Closure ainf Adjoin Beta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AcrisMemBetaAdicClosureAinfAdjoinBetaStatement.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AcrisMemBetaAdicClosureAinfAdjoinBetaStatement.lean#L8-L11

import Mathlib
import Definitions.hex_2f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AcrisMemBetaAdicClosureAinfAdjoinBeta
import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_80.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AcrisMemBetaAdicClosureAinfAdjoinBetaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.acris_mem_betaAdicClosure_ainfAdjoinBeta : ∀ (l : ℕ) [Fact l.Prime] (j : Per.Acris l →+* Per.BdRp l), IsCrisP j → ∀ (ϖ : Per.Fl l),
  (∀ a : Per.Acris0 l, (a : Per.AinfP l) ∈ Sa ϖ) → (∀ n : ℕ, Per.FilP l n = Ideal.span {betaD ϖ ^ n}) →
  ∀ x : Per.Acris l, j x ∈ Clos (Sg ϖ) (betaD ϖ) := by sorry
