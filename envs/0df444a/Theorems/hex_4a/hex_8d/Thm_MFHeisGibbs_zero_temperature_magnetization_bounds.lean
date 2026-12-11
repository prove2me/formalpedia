-- Prove2me | Theorems.hex_4a.hex_8d.Thm_MFHeisGibbs_zero_temperature_magnetization_bounds
-- name    : MFHeisGibbs.zero_temperature_magnetization_bounds
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T06:44:46.192686+00:00
-- url     : https://prove2.me/theorems/4a8d888e-2811-5514-95dc-a703ba47854d
-- title:
--   Magnetization bounds on the zero-temperature spectral gaps and mixing of three Heisenberg samplers
-- statement:
--   For the zero-temperature coherent, Davies and Gaussian-filtered mean-field spin-1/2 Heisenberg generators, let the elastic rate a equal c0 squared for the first two and b for the third. For any positive number n of spins and positive elastic rates, the physical spectral gap is at most 4a/n. At each nonnegative time t the worst-case trace distance to the normalized ground projector is at least exp(-4at/n)/2. The displayed distance inequality also extends to real t under the mission's matrix-exponential definition. The cold filter's downward parameter is arbitrary in these bounds.
-- source:
--   Raikovich, Mák, Czabán and Gilyén, The complete phase diagram of detailed-balanced Gibbs samplers for the mean-field Heisenberg model, arXiv:2610.06818, Theorem 3 (p. 36), quantitative bounds via the ground magnetization mode. Parent milestone: https://prove2.me/theorems/25f2ade2-9187-4226-a67c-4788450544ff

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_d8.hex_4e.Def_MFHeisGibbs_Gap
import Definitions.hex_c9.hex_83.Def_MFHeisGibbs_Mixing

open Filter Topology Matrix

namespace MFHeisGibbs

theorem zero_temperature_magnetization_bounds (n : ℕ+) (c₀ cm b : ℝ) (hc : 0 < c₀) (hb : 0 < b) :
    (specGap (LCinf c₀ cm n) ≤ 4*c₀^2/(n:ℝ) ∧
     specGap (LDinf c₀ cm n) ≤ 4*c₀^2/(n:ℝ) ∧
     specGap (LFinf cm b n) ≤ 4*b/(n:ℝ)) ∧
    ∀ t : ℝ, Real.exp (-(4*c₀^2/(n:ℝ)*t))/2 ≤ dL (LCinf c₀ cm n) t ∧
      Real.exp (-(4*c₀^2/(n:ℝ)*t))/2 ≤ dL (LDinf c₀ cm n) t ∧
      Real.exp (-(4*b/(n:ℝ)*t))/2 ≤ dL (LFinf cm b n) t := by sorry

end MFHeisGibbs
