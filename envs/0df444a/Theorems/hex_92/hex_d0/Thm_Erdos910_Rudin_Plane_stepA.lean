-- Prove2me | Theorems.hex_92.hex_d0.Thm_Erdos910_Rudin_Plane_stepA
-- name    : Erdos910.Rudin.Plane.stepA
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:31.15459+00:00
-- url     : https://prove2.me/theorems/92d08fbb-769b-5443-8e4f-69584125b896
-- title:
--   The A-step of Lemma 3
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. Suppose no composant of $I$ meets both $A$ and $B$. In the construction of Lemma 3, every state satisfying the invariant can be refined to one that handles $p$ (`ATask`): if $p = \varphi_U(x, y) \in A$ with $x \in (i, j+1)$ and $y \in H_U$, then no leaf over height $y$ contains $x$ in its interval.
--
--   _Role:_ keeps the separator $T$ of Lemma 3 away from $A$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/L3Step.lean#L190-L236

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Rudin_Continuum_L3Step

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (A B : Set E) (U : Section Q) (r : ℝ) (Ω : ℕ → ℝ × ℝ)
variable {A B U r Ω}

theorem Erdos910.Rudin.Plane.stepA (hcomp : ∀ p, ¬ ((composant Q.I p ∩ A).Nonempty ∧ (composant Q.I p ∩ B).Nonempty))
    {st : St} (hI : Inv A B U r Ω st) (p : E) :
    ∃ st', Inv A B U r Ω st' ∧ Rel st st' ∧ ATask A U p st' := by sorry
