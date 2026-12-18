-- Prove2me | Theorems.hex_a7.hex_4f.Thm_SellSuppInfo_theorem_1
-- name    : SellSuppInfo.theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:31:20.613285+00:00
-- url     : https://prove2.me/theorems/a74f1f45-5893-536c-9a79-bc2b678b591d
-- title:
--   Theorem 1 — matching utility characterizes full surplus extraction on every finite type space via confirm-or-correct signals
-- statement:
--   (Sufficiency) If the decision maker has matching utility, then for every interim-action selection: every signal $\pi$ has a confirm-or-correct signal, and for every finite type space $\mathcal T\subset\Pi$ and every assignment $\pi\mapsto\sigma(\pi)\in C(\pi)$, the menu $\{(\sigma(\pi),\bar U-U(\pi))\}_{\pi\in\mathcal T}$ is feasible (IC and IR) and gives every type $U(\sigma(\pi)\vee\pi)=\bar U$; in particular the data broker extracts the full surplus on $\mathcal T$.
--
--   (Necessity) Conversely, when every action is optimal in some state, if the data broker can extract the full surplus for every finite type space $\mathcal T\subset\Pi$, then the decision maker has matching utility.
--
--   Differences from the source:
--   - encoding: signals as finite partitions of Ω × [0,1] into (Lebesgue) measurable messages; U(π) = Σ µ(s) u(s) with posteriors µ(ω|s) → Signal: Finset of nonempty sets with Borel-measurable sections partitioning Ω × unitInterval; U(π) = Σ_s max_a Σ_ω µ0(ω) µ(s|ω) u(a,ω), the join value (7) summed over all pairs; reason: Lean convention; µ(s)·u(s) equals the unnormalized max for µ(s) > 0, null messages and null intersections contribute 0 as in (4) and (7); a Lebesgue-measurable message agrees with a Borel one up to a null set and every value depends on messages only through the measures of their sections, so restricting to Borel messages changes no value; same instances
--   - reading: a(s) an arbitrary tie-broken action in A*(s) (p. 16: results not affected by the choice) → sufficiency for every interim-action selection a; reason: the paper fixes an arbitrary selection; stating it for all selections specializes to any one
--   - reading: by offering each type π a confirm-or-correct signal at price t(π) = Ū − U(π) → C(π) nonempty, and for every assignment σ(π) ∈ C(π) the menu (σ(π), Ū − U(π)) is IC, IR and efficient, hence Definition 1 holds; reason: Step 4 of the proof (p. 37) proves it for any σ(π) ∈ C(π); nonemptiness keeps the clause from being vacuous
--   - encoding: every action is optimal in some state → Function.Surjective D.aStar; reason: same condition
-- source:
--   Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3, Theorem 1, p. 18

import Mathlib
import Definitions.hex_58.hex_83.Def_SellSuppInfo_Model
import Definitions.hex_b7.hex_40.Def_SellSuppInfo_Screening
import Definitions.hex_a4.hex_dc.Def_SellSuppInfo_ConfirmOrCorrect

namespace SellSuppInfo

/-- **Theorem 1** (Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3, Theorem 1,
p. 18). (Sufficiency) If the decision maker has matching utility, then for every interim-action
selection `a`: every signal `π` has a confirm-or-correct signal, and for every finite type space
`T` and every assignment `π ↦ σ(π) ∈ C(π)` of confirm-or-correct signals, the menu
`{(σ(π), Ū − U(π))}_{π∈T}` is feasible (IC and IR) and gives every type `U(σ(π) ∨ π) = Ū`;
so the data broker extracts the full surplus on every finite type space (Definition 1).
(Necessity) Conversely, when every action is optimal in some state, if the data broker can
extract the full surplus for every finite type space, then the decision maker has matching
utility.

**Formalization Note.** `C(π)` depends on the tie-broken interim action `a(s) ∈ A*(s)` (p. 16,
"the results are not affected by this choice"); sufficiency is stated for every selection.
"Every action is optimal in some state" is surjectivity of `a*`. The source's "can extract the
full surplus ... by offering each type `π` a confirm-or-correct signal at price `Ū − U(π)`" is
stated for every choice of confirm-or-correct signals, together with nonemptiness of `C(π)` (so
the clause is not vacuous) and the resulting full surplus extraction. -/
theorem theorem_1 {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A) :
    (MatchingUtility D →
      ∀ a : Set (Ω × unitInterval) → A, IsInterimSelection D a →
        (∀ π : Signal Ω, ∃ σc : Signal Ω, IsConfirmOrCorrect D a π σc) ∧
        ∀ T : Set (Signal Ω), T.Finite →
          (∀ σ : Signal Ω → Signal Ω, (∀ π ∈ T, IsConfirmOrCorrect D a π (σ π)) →
            IsFeasibleMenu D T σ (fun π => Ubar D - U D π) ∧
              ∀ π ∈ T, Ujoin D (σ π) π = Ubar D) ∧
          FullSurplusExtraction D T) ∧
    (Function.Surjective D.aStar →
      (∀ T : Set (Signal Ω), T.Finite → FullSurplusExtraction D T) →
        MatchingUtility D) := by sorry

end SellSuppInfo
