-- Prove2me | Theorems.hex_bc.hex_19.Thm_GlobalTheory_CuspRep_eval_eq_sum_lagrange_nodes
-- name    : GlobalTheory.CuspRep.eval_eq_sum_lagrange_nodes
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:41:56.945596+00:00
-- url     : https://prove2.me/theorems/bc1910ee-b9e5-5a20-98c4-bdc66add6dab
-- title:
--   Cusp Rep: eval eq sum lagrange nodes
-- statement:
--   The Cusp Rep construction uses the eval eq sum lagrange nodes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliDetEqLinearCombinationNatNodes.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliDetEqLinearCombinationNatNodes.lean#L12-L22

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetPolyMapMonic
import Definitions.hex_6b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDetEqLinearCombinationNatNodes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep
noncomputable section
open Polynomial Finset
open GlobalTheory GlobalTheory.CuspRep

theorem GlobalTheory.CuspRep.eval_eq_sum_lagrange_nodes (b : ℕ) (u : ℂ) (f : ℂ[X]) (hf : f.degree < ((b + 1 : ℕ) : WithBot ℕ)) :
    f.eval u = ∑ j : Fin (b + 1),
      (Lagrange.basis univ (fun j : Fin (b + 1) => ((j : ℕ) : ℂ)) j).eval u * f.eval ((j : ℕ) : ℂ) := by sorry
