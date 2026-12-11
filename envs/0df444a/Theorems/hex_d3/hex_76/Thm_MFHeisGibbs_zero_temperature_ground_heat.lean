-- Prove2me | Theorems.hex_d3.hex_76.Thm_MFHeisGibbs_zero_temperature_ground_heat
-- name    : MFHeisGibbs.zero_temperature_ground_heat
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T06:58:04.595256+00:00
-- url     : https://prove2.me/theorems/d37611b2-0b4c-5227-98ac-77d54587243c
-- title:
--   Ground-space trace-distance bound for the three zero-temperature Heisenberg samplers
-- statement:
--   Let $G=\Pi_J X\Pi_J$ be the ground compression of any density matrix on $n\ge2$ qubits, and let $\rho_\infty$ denote the normalized ground projection. For each of the three zero-temperature generators and $4at\ge n$,
--   $$\tfrac12\|e^{tL^\dagger}G-(\operatorname{Tr}G)\rho_\infty\|_1\le4\exp(-4at/n).$$
--   The elastic rate is $a=c_0^2$ for the coherent and Davies generators and $a=b$ for the OFT generator. The bounds hold for $0<c_0\le c_-$ and $b>0$. This subnormalized form includes states with zero initial ground mass.
-- source:
--   Raikovich, Mák, Czabán and Gilyén, https://arxiv.org/abs/2610.06818, argument for Theorem 3, Eqs. (109)–(111); use equation numbering to identify the result across versions.

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_c9.hex_83.Def_MFHeisGibbs_Mixing
open Matrix

namespace MFHeisGibbs

theorem zero_temperature_ground_heat : ∀ (n : ℕ+) (_ : 2 ≤ (n:ℕ)) (c₀ cm b : ℝ), 0 < c₀ → c₀ ≤ cm → 0 < b →
    let E := fun (L : Module.End ℂ (Op n)) (a : ℝ) =>
      ∀ (t : ℝ) (X : Op n), IsState X → (n:ℝ) ≤ 4*a*t →
        (1/2:ℝ) * WildeQIT.traceNorm (schrodFlow L t (groundProj n * X * groundProj n) -
          (groundProj n * X * groundProj n).trace • rhoInf n) ≤
        4 * Real.exp (-(4*a*t/(n:ℝ)))
    E (LCinf c₀ cm n) (c₀^2) ∧ E (LDinf c₀ cm n) (c₀^2) ∧ E (LFinf cm b n) b := by sorry

end MFHeisGibbs
