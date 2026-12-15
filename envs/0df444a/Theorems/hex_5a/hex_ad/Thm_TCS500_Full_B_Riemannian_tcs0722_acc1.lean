-- Prove2me | Theorems.hex_5a.hex_ad.Thm_TCS500_Full_B_Riemannian_tcs0722_acc1
-- name    : TCS500.Full.B.Riemannian.tcs0722_acc1
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:44:43.480112+00:00
-- url     : https://prove2.me/theorems/5aadba2b-804c-5a76-9ee4-49aa4b88effb
-- title:
--   TCS-0722 geodesically convex optimization with accuracy up to 1
-- statement:
--   There exist a deterministic first-order program $P$ and absolute constants
--   $C,a,b>0$ such that the conclusion of `TCS500.Full.B.Riemannian.tcs0722`
--   holds for every accuracy parameter $\varepsilon\in(0,1]$ (rather than only
--   $\varepsilon\le 1/2$), with exactly the same query bound
--   $\lfloor C(d+\zeta)^a\lceil\log(2/\varepsilon)\rceil\rfloor$ and the same
--   per-query operation bound $\lfloor C(d+\zeta)^b\rfloor$.
-- source:
--   TCS500 Atlas problem #426 (TCS-0722), formalized in Definitions.Def_TCS500_B_Riemannian; mild accuracy-range strengthening of TCS500.Full.B.Riemannian.tcs0722.

import Definitions.hex_6e.hex_fc.Def_TCS500_B_Riemannian
set_option autoImplicit true

noncomputable section

namespace TCS500.Full.B.Riemannian
open Classical Set
open scoped BigOperators ContDiff

theorem tcs0722_acc1 : ∃ (P : List Instr) (C a b : ℝ), 0<C ∧ 0<a ∧ 0<b ∧
  ∀ (d : Nat) (M : Type) [MetricSpace M] [CompleteSpace M] [ConnectedSpace M] [SecondCountableTopology M]
    (G : Atlas M d) (x₀ : M) (r L K ε : ℝ) (basis : Fin d → E d) (O : Primitives M d),
    1≤d → 0<r → 0<L → 0≤K → 0<ε → ε≤1 →
    tensorRules G → lengthMetric G → boundedCurvature G K →
    (∀ i j, inner G x₀ (basis i) (basis j) = if i=j then 1 else 0) →
    let D:=Metric.closedBall x₀ r
    stronglyConvex G D → faithful G D O → ∀ objective : D → ℝ,
    let f := extendObjective D objective
    (∀ x∈D, ∀ y∈D, |f x-f y|≤L*dist x y) →
    (∀ x∈D, ∀ y∈D, ∀ c, minimizing G x y c → ∀ t∈unitI, f (c t)≤(1-t)*f x+t*f y) →
    (∀ x∈D, ∃ g, subgradient D G O f x g) →
    let zeta:=if K=0 then 1 else r*Real.sqrt K/Real.tanh (r*Real.sqrt K)
    let Q:=⌊C*((d:ℝ)+zeta)^a * ⌈Real.log (2/ε)⌉₊⌋₊
    let H:=⌊C*((d:ℝ)+zeta)^b⌋₊
    solves D G O f P (ε*L*r) H ((Q+1)*(H+1)+1) Q H (start x₀ r L K ε basis) := by
  sorry

end TCS500.Full.B.Riemannian

end
