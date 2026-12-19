-- Prove2me | Theorems.hex_59.hex_57.Thm_MixedEFM_proposition_4_15
-- name    : MixedEFM.proposition_4_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-18T18:06:30.580851+00:00
-- url     : https://prove2.me/theorems/5957d635-7168-57de-9da9-0ed071d08848
-- title:
--   Proposition 4.15 — the nonempty Case-II.2 allocation is EF1 and envy-freeable
-- statement:
--   In Case II.2 with nonempty updated chore set, for every Algorithm 2 and Algorithm 6 execution, every Algorithm 7 output and every residual IMWM run, the constructed allocation is complete, EF1 and envy-freeable. On binary codes of rational instances with at least one agent and of an Algorithm 2 state, a uniform polynomial-time function returns an allocation that, on a Case-II.2 state, is the allocation constructed from some Algorithm 6 run, whenever that run leaves nonempty $\widehat Z$.
--
--   Differences from the source:
--   - reading: the allocation described above under Case II.2 → the branch where the Algorithm 6 output has nonempty Ẑ; reason: the empty branch is sent to Algorithm 5 (p. 25) and Algorithm 7 requires k ≥ 1.
--   - encoding: the allocation is complete → Allocation gives every item an owner and CaseIIAllocation fixes the owner of every chore bundle and residual item; reason: type-level encoding of a complete partition.
--   - encoding: the allocation can be computed in polynomial time → a total CookPvsNP.PolyTimeComputable function on canonical binary codes whose value encodes the constructed allocation of the Case-II.2 pipeline for some resolution of its choices; reason: explicit machine model and coding.
-- source:
--   arXiv:2511.04891v2, Proposition 4.15, pp. 28-29

import Definitions.hex_36.hex_54.Def_MixedEFM_Algorithm7Output

namespace MixedEFM

/-- Proposition 4.15 (arXiv:2511.04891v2, pp.28--29), on its actual non-empty-updated-chore
branch: for every Algorithm 2 output with `1 ≤ |Z| ≤ n − 1`, every Algorithm 6 output with
`Ẑ ≠ ∅`, every Algorithm 7 output and every residual IMWM run, the allocation is EF1 and
envy-freeable; and on binary rational inputs one fixed resolution of the whole Case-II.2
construction is computable in polynomial time.  Completeness is carried by `Allocation.owner`
and `CaseIIAllocation`. -/
theorem proposition_4_15 :
    (∀ {Agent Item : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
      [Fintype Item] [DecidableEq Item] (I : Model Agent Item)
      (D : ExpansionInput Agent Item) (s : ExpansionState Agent Item D)
      (F : CoverMatching D.k Agent) (A : Allocation Agent Item),
      CaseIIInput I D →
      Algorithm7Output I D s F → CaseIIAllocation I D s F A →
      Fairness.EF1 I A ∧ Fairness.EnvyFreeable I A) ∧
    ∃ f : List Bool → List Bool, CookPvsNP.PolyTimeComputable f ∧
      ∀ I : RatInstance, 0 < I.n → ∀ input : BundleState (Fin I.m),
      ∃ A : Allocation (Fin I.n) (Fin I.m),
        f (I.code ++ bundleStateCode input) = RatInstance.allocationCode A ∧
        (Algorithm2Output I.toModel input → 1 ≤ input.chores.card →
          input.chores.card < I.n →
          ∃ out : RefineState (Fin I.m), Algorithm6Output I.toModel input out ∧
            (out.chores.Nonempty →
              ∃ (D : ExpansionInput (Fin I.n) (Fin I.m)) (s : ExpansionState (Fin I.n) (Fin I.m) D)
                (F : CoverMatching D.k (Fin I.n)),
                ExpansionInputOf out D ∧ Algorithm7Output I.toModel D s F ∧
                CaseIIAllocation I.toModel D s F A)) := by sorry

end MixedEFM
