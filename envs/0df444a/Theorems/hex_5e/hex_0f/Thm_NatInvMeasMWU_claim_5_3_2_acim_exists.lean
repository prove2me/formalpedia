-- Prove2me | Theorems.hex_5e.hex_0f.Thm_NatInvMeasMWU_claim_5_3_2_acim_exists
-- name    : NatInvMeasMWU.claim_5_3_2_acim_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:28:11.291089+00:00
-- url     : https://prove2.me/theorems/5e0f0a90-2431-5493-a287-0be8a0a49224
-- title:
--   Section 5.3.2 — existence of an absolutely continuous invariant probability measure for $f_{MW}$
-- statement:
--   Let $(a,b)$ satisfy $27.5\le a\le 40$, $\tfrac14\le b\le\tfrac12$, and let the conjugate MWU map $F_{a,b}(y)=y+b-\frac{1}{e^{-ay}+1}$ satisfy
--
--   $$F_{a,b}^2(y_r)=y_l,\qquad F_{a,b}^3(y_l)=y_f,$$
--
--   where $y_l,y_r$ are the left/right critical points and $y_f$ the fixed point of $F_{a,b}$ (images of $c_l,c_r$ and $b$ under $x\mapsto\frac1a\ln\frac{x}{1-x}$). Then the MWU map
--
--   $$f_{MW}(x)=\frac{x}{x+(1-x)e^{a(x-b)}}$$
--
--   on $[0,1]$ has an absolutely continuous invariant probability measure (acim). This is a Borel probability measure $\mu$ on $[0,1]$ with $\mu(f_{MW}^{-1}A)=\mu(A)$ for all Borel $A$ and $\mu\ll\mathrm{Leb}$.
--
--   This is the existence part of the Section 5.3.2 claim. The paper deduces it from Misiurewicz's theorem [38]: both critical orbits land on the repelling fixed point, so the map is of Misiurewicz type.
--
--   **Formalization Note** The measure lives on the subtype `unitInterval` and `volume` there is Lebesgue measure; `IsACIP` bundles probability, invariance (`MeasurePreserving`) and absolute continuity.
-- source:
--   Bielawski, Chotibut, Falniowski, Misiurewicz, Piliouras, arXiv:2607.21805v1, Section 5.3.2, p. 11 (PDF 12): 'By [38], this implies the existence of such measure' ([38] = M. Misiurewicz, Absolutely continuous measures for certain maps of an interval, Publ. Math. IHES 53 (1981))

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_b3.hex_9d.Def_NatInvMeasMWU_Interval
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open MeasureTheory

namespace NatInvMeasMWU

theorem claim_5_3_2_acim_exists (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∃ μ : Measure unitInterval, IsACIP (fMWI a b) μ := by sorry

end NatInvMeasMWU
