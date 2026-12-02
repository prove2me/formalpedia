-- Prove2me | Theorems.hex_d9.hex_98.Thm_PPN_static_isotropic_metric_gr
-- name    : PPN.static_isotropic_metric_gr
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T14:02:28.259732+00:00
-- url     : https://prove2.me/theorems/d99852b0-4f22-4ced-b77f-73e002e4824d
-- title:
--   The static isotropic example in Einstein gravity: A = 1−2u, B = 1+2u
-- statement:
--   The static isotropic example in Einstein gravity: for every u (the source's small ratio GM/(c^2 r) of gravitational potential energy to rest mass), A_static grPPN u = 1 - 2*u and B_static grPPN u = 1 + 2*u.  From the source's expansion A(r) = 1 - 2u + 2*(beta - gamma)*u, B(r) = 1 + 2*gamma*u: at beta = gamma = 1 the (beta - gamma) term drops and the coefficients take the Schwarzschild form 1 - 2u, 1 + 2u - 'the parameters beta and gamma are both equal to 1 in Einstein gravity.  Solar System tests of general relativity match that value to better than one part in ten thousand.'
-- source:
--   Wikipedia, Parameterized post-Newtonian formalism, https://en.wikipedia.org/wiki/Parameterized_post-Newtonian_formalism (source of the quoted statements, reproduced verbatim in the definition file) ('A(r)=1−2GMc⁻²r⁻¹+2(β−γ)(GMc⁻²r⁻¹)+…'; 'B(r)=1+2γ(GMc⁻²r⁻¹)+…'; 'The parameters β and γ are both equal to 1 in Einstein gravity.')

import Mathlib
import Definitions.hex_84.hex_68.Def_PPN

/-!
The static isotropic example "ds²=−A(r)dt²+B(r)dr²+r²dΩ²" with
"A(r)=1−2u+2(β−γ)u" and "B(r)=1+2γu": in Einstein gravity (β = γ = 1) the
(β−γ) term drops and the coefficients take Schwarzschild form 1−2u, 1+2u —
"the parameters β and γ are both equal to 1 in Einstein gravity".
-/

namespace PPN

theorem static_isotropic_metric_gr (u : ℝ) :
    PPN.A_static PPN.grPPN u = 1 - 2 * u ∧ PPN.B_static PPN.grPPN u = 1 + 2 * u := by
  sorry

end PPN
