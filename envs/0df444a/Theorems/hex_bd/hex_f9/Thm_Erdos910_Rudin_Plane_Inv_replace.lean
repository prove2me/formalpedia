-- Prove2me | Theorems.hex_bd.hex_f9.Thm_Erdos910_Rudin_Plane_Inv_replace
-- name    : Erdos910.Rudin.Plane.Inv.replace
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:22.484745+00:00
-- url     : https://prove2.me/theorems/bdf9b97f-9f57-52b5-81aa-a41907a24afb
-- title:
--   Splitting a leaf keeps the invariant of Lemma 3
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. A *box* $(a, b) \times C$ in the coordinates of a section $U$ (`Box`) is the region $\varphi_k((a,b) \times C)$, where $i < a < b < j+1$ and $C$ is relatively open in $H_U$ (`Ok`). Its ends are $\varphi_k(\{a\} \times C)$ and $\varphi_k(\{b\} \times C)$, and it is in $G(S)$ (`GB`) when $S$ misses its ends and the box minus $S$ splits into two disjoint sets, open in $I$, whose closures contain the left and the right end. A box has *property λ* (`Lam A B U β`) if it is in $G(S)$ for some separator $S$ of $I$ missing $A$ such that every section in $G(S)$ meets $B$. In the construction of Lemma 3, a state consists of a set of leaves (boxes) and chosen points, with an invariant (`Inv`: leaves have property λ, have disjoint height sets covering $H_U$, and so on). If a leaf $\beta$ is replaced by two boxes $\beta_1, \beta_2$ with property λ inside it, whose height sets partition that of $\beta$ and which keep each chosen point of their heights strictly inside, then the new state satisfies the invariant and refines the old one (`Rel`).
--
--   _Role:_ a bookkeeping step of Lemma 3.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/L3Step.lean#L92-L150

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

theorem Erdos910.Rudin.Plane.Inv.replace {st : St} (hI : Inv A B U r Ω st) {β β₁ β₂ : Box} (hβ : β ∈ st.L)
    (hC : β₁.C ∪ β₂.C = β.C) (hd : Disjoint β₁.C β₂.C) (hok₁ : β₁.Ok U) (hok₂ : β₂.Ok U)
    (hl₁ : Lam A B U β₁) (hl₂ : Lam A B U β₂)
    (ha₁ : β.a ≤ β₁.a) (hb₁ : β₁.b ≤ β.b) (ha₂ : β.a ≤ β₂.a) (hb₂ : β₂.b ≤ β.b)
    (hp₁ : ∀ m x y, st.pt m = some (x, y) → y ∈ β₁.C → x ∈ Ioo β₁.a β₁.b)
    (hp₂ : ∀ m x y, st.pt m = some (x, y) → y ∈ β₂.C → x ∈ Ioo β₂.a β₂.b) :
    Inv A B U r Ω ⟨(st.L \ {β}) ∪ {β₁, β₂}, st.pt⟩ ∧
      Rel st ⟨(st.L \ {β}) ∪ {β₁, β₂}, st.pt⟩ := by sorry
