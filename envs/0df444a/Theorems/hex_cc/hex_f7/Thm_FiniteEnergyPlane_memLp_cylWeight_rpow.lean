-- Prove2me | Theorems.hex_cc.hex_f7.Thm_FiniteEnergyPlane_memLp_cylWeight_rpow
-- name    : FiniteEnergyPlane.memLp_cylWeight_rpow
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T09:22:44.902404+00:00
-- url     : https://prove2.me/theorems/ccf7307a-b40c-5e9f-ad7d-23022487bcd1
-- title:
--   Positive powers of the puncture weight are in $L^4(w^{-2}dA)$
-- statement:
--   Let $\Gamma_0\subset\mathbb{C}$ be finite, $w(z)=\prod_{z_j\in\Gamma_0}|z-z_j|$, and $\mu$ the measure $w^{-2}\,dA$ on the open unit disk $D$ (Lebesgue measure restricted to $D$, with density $w(z)^{-2}$). Then for every $\beta>0$,
--   $$w^\beta\in L^4(\mu),\qquad\text{i.e.}\qquad \int_D w(z)^{4\beta-2}\,dA(z)<\infty .$$
--
--   Role: for $C\ge0$ and $\beta>0$, $C\,w^\beta$ is an $L^4(w^{-2}dA)$ dominating function for functions on the punctured disk $D\setminus\Gamma_0$ that are bounded away from $\Gamma_0$ and vanish at a positive power rate at each point of $\Gamma_0$. This is the typical form of domination needed for parameter-dependent integrands in the weighted Sobolev spaces of the cylindrical metric (Hofer–Wysocki–Zehnder (1999), Fredholm setup of Theorem 1.15).
--
--   **Formalization Note** $w$ is `cylWeight Γ₀` and $\mu$ is `cylDiskMeasure Γ₀` from the definition `FiniteEnergyPlane_GraphChart`; $w^\beta$ is the real power `fun z => cylWeight Γ₀ z ^ β`, and the conclusion is `MemLp (fun z => cylWeight Γ₀ z ^ β) 4 (cylDiskMeasure Γ₀)`.
-- source:
--   Standard (integrability of $|z|^{a}$, $a>-2$, near the origin in the plane); weights as in H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, Birkhäuser 1999, § 11

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Set
open scoped ENNReal

/-- Positive real powers of the weight `cylWeight Γ₀ z = ∏_{w ∈ Γ₀} |z - w|` lie in
`L⁴(cylDiskMeasure Γ₀)`, the `L⁴` space of the unit disk with density `cylWeight Γ₀⁻²`. So
`C · cylWeight Γ₀ ^ β` (`β > 0`) is an `L⁴` dominating function for maps on the punctured disk
that decay like a positive power of the distance to `Γ₀`. -/
theorem memLp_cylWeight_rpow (Γ₀ : Finset ℂ) (β : ℝ) (hβ : 0 < β) :
    MemLp (fun z => cylWeight Γ₀ z ^ β) 4 (cylDiskMeasure Γ₀) := by
  sorry

end FiniteEnergyPlane
