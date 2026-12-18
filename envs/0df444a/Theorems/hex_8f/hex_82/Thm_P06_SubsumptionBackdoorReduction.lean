-- Prove2me | Theorems.hex_8f.hex_82.Thm_P06_SubsumptionBackdoorReduction
-- name    : P06_SubsumptionBackdoorReduction
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T09:14:34.901365+00:00
-- url     : https://prove2.me/theorems/8f82262f-ca27-566d-a525-8a02cc654404
-- title:
--   A width-three unsatisfiable-CNF reduction for strong backdoors under subsumption
-- statement:
--   For any finite CNF G, add fresh variables x,u,v,w,z and the five clauses x∨u, x∨v, x∨w, z and ¬z. Take the original variables of G as the specified backdoor B. Under the stated residual-clause deduplication and subsumption semantics, B is a strong two-occurrence backdoor for the enlarged formula if and only if G is unsatisfiable. The enlarged formula is always unsatisfiable, has at most five more clauses, preserves width at most three, and B has exactly as many elements as the original set of variables. For any finite input, failure of the given-backdoor property is equivalent to an assignment together with three distinct minimal residual clauses containing one variable. This formalizes the reduction and counterexample characterization, not a machine-model formalization of coNP-completeness.
-- source:
--   P06 research archive, strong two-occurrence backdoors with subsumption; no originality claim.

import Definitions.hex_c1.hex_23.Def_P06_SubsumptionBackdoorModel

theorem P06_SubsumptionBackdoorReduction {α : Type} [Fintype α] [DecidableEq α]
    (G : SubsumptionReduction.CNF α) :
    (SubsumptionReduction.verifiesCandidate G ↔
      ¬ ∃ σ : α → Bool, SubsumptionReduction.satisfiesCNF σ G) ∧
    (¬ ∃ ρ : Sum α (Fin 5) → Bool,
      SubsumptionReduction.satisfiesCNF ρ (SubsumptionReduction.reductionFormula G)) ∧
    (SubsumptionReduction.widthAtMostThree G →
      SubsumptionReduction.widthAtMostThree (SubsumptionReduction.reductionFormula G)) ∧
    (SubsumptionReduction.reductionFormula G).card ≤ G.card + 5 ∧
    (SubsumptionReduction.assignedVars G).card =
      (SubsumptionReduction.formulaVariables G).card ∧
    (∀ (B : Finset α) (F : SubsumptionReduction.CNF α),
      SubsumptionReduction.badCertificateGivenBackdoor B F ↔
        ¬ SubsumptionReduction.verifiesGivenBackdoor B F) := by sorry
