-- Prove2me | Theorems.hex_b8.hex_c2.Thm_RH_Transport_PhysicalAnalytic_NormalizedPrincipal_actual_ray_principal_comparison_at_08749570697994
-- name    : RH.Transport.PhysicalAnalytic.NormalizedPrincipal.actual_ray_principal_comparison_at_08749570697994
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T04:29:04.349666+00:00
-- url     : https://prove2.me/theorems/b8c20b48-a5e8-4485-865d-df66ab7e393b
-- title:
--   Normalized principal-ray sums approximate the Hecke signal at the retuned boundary
-- statement:
--   Let $\mathcal O=\mathbb Z[\zeta_3]$, and let $\beta$ be the supremum used in the formalized family of Hecke $L$-functions. The zero set excludes the principal pole and includes the sentinel $1/2$. Fix
--   $$
--   p=\frac{214651003}{1250000000000},\quad b=\frac{192821}{1562500},\quad
--   \ell=\frac16+p,\quad l_x=\frac{1-\ell-b}{2},\quad l_y=\frac{1-\ell+b}{2},\quad B_p=\frac78-\frac p4.
--   $$
--
--   Take a nonzero ideal $M$ of $\mathcal O$ with finite quotient and a subgroup $H$ of its quotient units containing the global units. Let $\eta$ be a Hecke character, and let $S$ satisfy the source exclusions. Use distinct slot exponents $\ell_j\ge\ell_{\min}>0$ summing to $\ell$. The slot windows are smooth, nonnegative, bounded and nonzero, with compact support in $(c,d)$ for $0<c\le d$. Use two nonnegative, nonzero Schwartz windows supported in positive compact intervals. Assume $0<e\le 1/1000$, $\nu>0$, and $B_p<\beta+e\le2$.
--
--   For each large scale $Z$, take the slot pools $T_j$ in the identity ray class with ranges $(cZ^{\ell_j},dZ^{\ell_j})$ and exclusions $S$. Write $R(Z)$ for the sum of principal row integrals at scales $Z^{l_x},Z^{l_y},Z$, weighted by the slot windows. Write $\mathcal N(Z)$ for the source residue constant times the principal scalar formed from the slot masses, and put $\sigma=-2/3-b/6$. Then there is $C>0$ such that for all sufficiently large $Z$, $\mathcal N(Z)\ne 0$ and
--   $$
--   \left|\frac{R(Z)}{\mathcal N(Z)}-\mathrm{Sig}_{\eta,S}(\sigma;Z)\right|
--   \le C\left(Z^{\beta+\sigma-1/4000+\nu}+Z^{\beta+\sigma+e-B_p\ell_{\min}}\right).
--   $$
--   Here $\mathrm{Sig}_{\eta,S}$ is the Hecke signal with the Euler factors in $S$ removed and the source correction included. This is the principal-row comparison used in the transport proof at $B_p=0.8749570697994$.
-- source:
--   Retuning of LW56e2's actual_ray_principal_comparison, NormalizedPrincipal.lean, lines 19–48 at commit b83dbbd. https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/Transport/PhysicalAnalytic/NormalizedPrincipal.lean#L19-L48 The predecessor formalization is https://prove2.me/theorems/99860211-f086-4bfd-b4e4-a40da2548e88.

import Definitions.hex_18.hex_20.Def_OAIHecke78B027
import Definitions.hex_b0.hex_87.Def_Transport_Geometry
set_option autoImplicit false

namespace RH.Transport.PhysicalAnalytic.NormalizedPrincipal

noncomputable section

open scoped Classical BigOperators Topology ContDiff

open Complex Filter

open OAI OAI.SevenEighths

open HeckeFamily ProbePhysical CompletedGauss ProbeFiniteProductBounds

open PrincipalMellinResidues PrincipalSignalComparison ProbePrincipalResidueActual ProbeRaySlots

local notation "Id" => Ideal HeckeFamily.O

theorem actual_ray_principal_comparison_at_08749570697994 {K : ℕ}
    (M : Id) [NeZero M] [Finite (HeckeFamily.O ⧸ M)]
    (H : Subgroup (HeckeFamily.O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤ H)
    (η : Character) (S : Finset Id) (hS : SourceExclusions S)
    (c d B ellMin : ℝ) (hc : 0< c) (hd : c≤ d) (hB : 0≤ B) (hmin : 0< ellMin)
    (ell : Fin K→ℝ) (hell : ∀j,ellMin≤ ell j) (hdis : Function.Injective ell)
    (hsum : (∑j,ell j)=(Geometry.ell (214651003 / 1250000000000 : ℝ)))
    (W : Fin K→ℝ→ℝ) (hW : ∀j,ContDiff ℝ ∞ (W j))
    (hcompact : ∀j,HasCompactSupport (W j))
    (hsupp : ∀j,Function.support (W j)⊆Set.Ioo c d)
    (hWbounds : ∀j y,0≤ W j y ∧ W j y≤ B) (hne : ∀j,W j≠0)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0< a0) (ha1 : 0< a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (hr0 : ∀y,(W0 y).im=0) (hr1 : ∀y,(W1 y).im=0)
    (hp0 : ∀y,0≤(W0 y).re) (hp1 : ∀y,0≤(W1 y).re) (hn0 : W0≠0) (hn1 : W1≠0)
    (e nu : ℝ) (he : 0< e) (hehi : e≤1/1000) (hnu : 0< nu)
    (ha : (Geometry.boundary (214651003 / 1250000000000 : ℝ))< HeckeZeroSupremum.beta+e) (ha2 : HeckeZeroSupremum.beta+e≤2) :
    letI : NeZero (∏p∈S,p) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
    ∃C : ℝ,0< C ∧ ∀ᶠZ : ℝ in atTop,
      let T := fun j=>pool (RayQuotient.identityClass M H) S c d (Z^(ell j))
      let normer := sourceResidueConstant W0 W1 (∏p∈S,p)*
        (Probe.principalScalar Finset.univ Z (Geometry.ell (214651003 / 1250000000000 : ℝ))
          (slotMass T (residueWeights W (fun j=>Z^(ell j)))) : ℂ)
      normer≠0 ∧
      ‖(∑P:(∀j,T j),(∏j,(W j ((Ideal.absNorm (P j).val.val:ℝ)/Z^(ell j)):ℂ))*
        principalRowIntegral η S (fun j=>primaryGenerator (P j).val.val)
          W0 W1 (Z^(((1 - (Geometry.ell (214651003 / 1250000000000 : ℝ)) - (192821 / 1562500 : ℝ)) / 2):ℝ)) (Z^(((1 - (Geometry.ell (214651003 / 1250000000000 : ℝ)) + (192821 / 1562500 : ℝ)) / 2):ℝ)) Z)/normer-
        HeckeSignal.signal (η.excludePrimes S hS.prime) (sourceCorrection η S) (-2/3-(192821 / 1562500 : ℝ)/6 : ℝ) Z‖≤
      C*(Z^(HeckeZeroSupremum.beta+(-2/3-(192821 / 1562500 : ℝ)/6 : ℝ)-1/4000+nu)+
        Z^(HeckeZeroSupremum.beta+(-2/3-(192821 / 1562500 : ℝ)/6 : ℝ)+e-((Geometry.boundary (214651003 / 1250000000000 : ℝ)))*ellMin)) := by sorry

end

end RH.Transport.PhysicalAnalytic.NormalizedPrincipal
