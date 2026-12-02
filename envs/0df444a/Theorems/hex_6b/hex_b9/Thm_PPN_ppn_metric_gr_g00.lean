-- Prove2me | Theorems.hex_6b.hex_b9.Thm_PPN_ppn_metric_gr_g00
-- name    : PPN.ppn_metric_gr_g00
-- status  : Proved
-- author  : @LG
-- created : 2026-11-27T14:03:12.702181+00:00
-- url     : https://prove2.me/theorems/6bb98c76-4e1d-5282-981a-fe3101c9d677
-- title:
--   The g00 component in Einstein gravity: g00 = −1 + 2U − 2U² + 4Φ₁ + 6Φ₂ + 2Φ₃ + 6Φ₄ (goal)
-- statement:
--   Goal: the source's g00 component in Einstein gravity.  The general PPN expression g00 = -1 + 2U - 2*beta*U^2 - 2*xi*PhiW + (2*gamma + 2 + alpha3 + zeta1 - 2*xi)*Phi1 + 2*(3*gamma - 2*beta + 1 + beta2 + xi)*Phi2 + 2*(1 + zeta3)*Phi3 + 2*(3*gamma + 3*zeta4 - 2*xi)*Phi4 - (zeta1 - 2*xi)*A - (alpha1 - alpha2 - alpha3)*w2U - alpha2*wiwjUij + (2*alpha3 - alpha1)*wiVi, evaluated at grPPN (gamma = beta = 1, all alpha-zeta parameters zero), collapses to the standard GR post-Newtonian form g00 = -1 + 2U - 2*U^2 + 4*Phi1 + 6*Phi2 + 2*Phi3 + 6*Phi4.  Route: substitute the ten beta-delta values and the vanishing alpha-zeta values (items 1-2) into the eleven coefficient expressions: -2*beta*U^2 = -2*U^2; (2 + 2 + 0 + 0 - 0) = 4 on Phi1; 2*(3 - 2 + 1 + 1 + 0) = 6 on Phi2; 2*(1 + 0) = 2 on Phi3; 2*(3 + 0 - 0) = 6 on Phi4; and every remaining term (PhiW, A, w2U, wiwjUij, wiVi) carries a vanishing coefficient and drops.
-- source:
--   Wikipedia, Parameterized post-Newtonian formalism, https://en.wikipedia.org/wiki/Parameterized_post-Newtonian_formalism (source of the quoted statements, reproduced verbatim in the definition file) ('g00=−1+2U−2βU2−2ξΦW+(2γ+2+α3+ζ1−2ξ)Φ1+2(3γ−2β+1+β2+ξ)Φ2 +2(1+ζ3)Φ3+2(3γ+3ζ4−2ξ)Φ4−(ζ1−2ξ)A−(α1−α2−α3)w2U −α2wiwjUij+(2α3−α1)wiVi')

import Mathlib
import Definitions.hex_84.hex_68.Def_PPN

/-!
Goal: the source's g00 component in Einstein gravity. With the GR parameters
"γ=β=β1=β2=β3=β4=Δ1=Δ2=1 and ζ=η=0" and hence all alpha-zeta parameters
zero ("γ=β=1 and α1=α2=α3=ζ1=ζ2=ζ3=ζ4=ξ=0"), the general PPN expression
"−1+2U−2βU²−2ξΦ_W+(2γ+2+α3+ζ1−2ξ)Φ₁+2(3γ−2β+1+β2+ξ)Φ₂+2(1+ζ3)Φ₃
+2(3γ+3ζ4−2ξ)Φ₄−(ζ1−2ξ)A−(α1−α2−α3)w²U−α2w_iw_jU^ij+(2α3−α1)w_iV_i"
collapses to the standard GR post-Newtonian form
g00 = −1 + 2U − 2U² + 4Φ₁ + 6Φ₂ + 2Φ₃ + 6Φ₄.
-/

namespace PPN

theorem ppn_metric_gr_g00 (Φ : PPN.PPNPotentials) :
    PPN.g00 PPN.grPPN Φ
      = -1 + 2 * Φ.U - 2 * Φ.U ^ 2 + 4 * Φ.Phi1 + 6 * Φ.Phi2
        + 2 * Φ.Phi3 + 6 * Φ.Phi4 := by
  sorry

end PPN
