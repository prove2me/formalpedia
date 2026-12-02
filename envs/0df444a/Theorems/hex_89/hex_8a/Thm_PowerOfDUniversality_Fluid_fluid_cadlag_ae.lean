-- Prove2me | Theorems.hex_89.hex_8a.Thm_PowerOfDUniversality_Fluid_fluid_cadlag_ae
-- name    : PowerOfDUniversality.Fluid.fluid_cadlag_ae
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:34:50.12339+00:00
-- url     : https://prove2.me/theorems/898ae29d-0ce4-5aa7-933c-8323d7c42388
-- title:
--   Fluid-scaled occupancy paths are almost surely càdlàg in $\ell^1$
-- statement:
--   Let a system with $N\ge1$ servers, buffer $b$ and arrival rate $\lambda\ge0$ be built from its uniformized clock (i.i.d. $\mathrm{Exp}(\lambda+N)$ inter-event times) and its marks. Let it run under an arbitrary dispatch scheme $\Pi$.
--
--   Then almost surely the fluid-scaled occupancy path $t\mapsto q(t)=Q^\Pi(t)/N$ is càdlàg in $\ell^1$:
--
--   1. it is right-continuous at every $t\ge0$, $\|q(s)-q(t)\|_1\to0$ as $s\downarrow t$;
--   2. it has a left limit at every $t>0$.
--
--   The reason is that almost surely only finitely many clock events fall in any bounded interval, so the path is piecewise constant with finitely many jumps on compacts. This places $q^{d(N)}$ in $D_{\ell^1}[0,\infty)$, as required in Theorem 2.1.
-- source:
--   Mukherjee, Borst, van Leeuwaarden, Whiting, Universality of Power-of-d Load Balancing in Many-Server Systems, arXiv:1612.00723v2, §2.1 (p. 4) and §3 (pp. 10–15); the processes $q^{d(N)}$ of Theorem 2.1 live in $D_{\ell^1}[0,\infty)$

import Mathlib
import Definitions.hex_57.hex_23.Def_PowerOfDUniversality_Fluid_Model
import Definitions.hex_93.hex_bb.Def_PowerOfDUniversality_Fluid_FluidSpace

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace PowerOfDUniversality.Fluid

theorem fluid_cadlag_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {b : ℕ∞} {lam : ℝ} (hN : 1 ≤ N) (hlam : 0 ≤ lam) (sys : System P N b lam)
    (pol : Scheme) : ∀ᵐ ω ∂P, IsCadlagL1 (fun t => sys.fluid pol ω t) := by sorry

end PowerOfDUniversality.Fluid
