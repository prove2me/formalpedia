-- Prove2me | Theorems.hex_c3.hex_bf.Thm_PPN_ppn_metric_gr_spatial_mixed
-- name    : PPN.ppn_metric_gr_spatial_mixed
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T14:02:53.464201+00:00
-- url     : https://prove2.me/theorems/c3bfac0c-4dd1-4ef7-b1de-459fce05508f
-- title:
--   The spatial and mixed components in GR: gij = (1+2U)δij, g0i = −(7/2)V_i − (1/2)W_i
-- statement:
--   The spatial and mixed metric components in Einstein gravity: for all real U, V, W, wU, wjUij and spatial indices i, j, gij grPPN U i j = (1 + 2*U) * delta3 i j and g0i grPPN V W wU wjUij = -(7/2)*V - (1/2)*W.  Route: in gij = (1 + 2*gamma*U)*delta3, substitute gamma = 1; in g0i = -(1/2)*(4*gamma + 3 + alpha1 - alpha2 + zeta1 - 2*xi)*V - (1/2)*(1 + alpha2 - zeta1 + 2*xi)*W - (1/2)*(alpha1 - 2*alpha2)*wU - alpha2*wjUij, substitute gamma = 1 and the vanishing preferred-frame parameters alpha1 = alpha2 = zeta1 = xi = 0 (previous item): the V-coefficient becomes (1/2)*(4 + 3) = 7/2, the W-coefficient (1/2), and the wU and wjUij terms vanish - the standard GR post-Newtonian form.
-- source:
--   Wikipedia, Parameterized post-Newtonian formalism, https://en.wikipedia.org/wiki/Parameterized_post-Newtonian_formalism (source of the quoted statements, reproduced verbatim in the definition file) ('g0i=−12(4γ+3+α1−α2+ζ1−2ξ)Vi−12(1+α2−ζ1+2ξ)Wi−12(α1−2α2)wiU−α2wjUij'; 'gij=(1+2γU)δij')

import Mathlib
import Definitions.hex_84.hex_68.Def_PPN

/-!
The spatial and mixed components in GR: "gij=(1+2γU)δij" becomes
gij = (1+2U)δij, and the g0i component "−½(4γ+3+α1−α2+ζ1−2ξ)V_i
−½(1+α2−ζ1+2ξ)W_i−½(α1−2α2)w_iU−α2w_jU^ij" becomes −(7/2)V_i − (1/2)W_i
as the preferred-frame terms α1 = α2 = ζ1 = ξ = 0 vanish (giving the
standard GR form g0i = −(7/2)V_i − (1/2)W_i).
-/

namespace PPN

theorem ppn_metric_gr_spatial_mixed (U V W wU wjUij : ℝ) (i j : Fin 3) :
    PPN.gij PPN.grPPN U i j = (1 + 2 * U) * PPN.delta3 i j
      ∧ PPN.g0i PPN.grPPN V W wU wjUij
        = -(7 / 2 : ℝ) * V - (1 / 2 : ℝ) * W := by
  sorry

end PPN
