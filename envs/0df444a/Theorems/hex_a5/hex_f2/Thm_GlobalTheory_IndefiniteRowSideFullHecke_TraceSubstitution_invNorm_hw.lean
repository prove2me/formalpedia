-- Prove2me | Theorems.hex_a5.hex_f2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceSubstitution_invNorm_hw
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceSubstitution.invNorm_hw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:39:46.621769+00:00
-- url     : https://prove2.me/theorems/a5f230e2-18a2-5faa-8814-4dfd888efb93
-- title:
--   Trace Substitution: inv Norm hw
-- statement:
--   The Trace Substitution construction uses the inv Norm hw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TraceSubstitution.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TraceSubstitution.lean#L93-L95

import Mathlib
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_ea.hex_cf.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LRowstLemmas
import Definitions.hex_1b.hex_ae.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TraceSubstitution
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TraceSubstitution
open Formalism.GradedWeylDivisibility Formalism.L2.DIV

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceSubstitution.invNorm_hw {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ) (hν : Antitone ν) :
    invNorm hn ν ⟨hw ℂ hn ν, hwMem ℂ r n hn ν hν⟩ = 1 := by sorry
