-- Prove2me | Theorems.hex_89.hex_fd.Thm_RH_Transport_PhysicalHigh_actual_high_probe_from_raw_moments_at_08749570697994
-- name    : RH.Transport.PhysicalHigh.actual_high_probe_from_raw_moments_at_08749570697994
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T17:58:18.220998+00:00
-- url     : https://prove2.me/theorems/89fde998-f7ad-4c9b-8db8-6b8bbee7cc96
-- title:
--   Retuned high physical probe from raw moments
-- statement:
--   The specified raw-moment estimates give the high physical-probe comparison at the exact retuned scales, with the stated quantitative budget and support conditions.
-- source:
--   https://prove2.me/theorems/46e66f1e-1703-4eb1-bf87-7d4008d868b5

import Definitions.hex_90.hex_13.Def_OAIHecke78B028
import Definitions.hex_b0.hex_87.Def_Transport_Geometry
import Mathlib
import Definitions.hex_2d.hex_47.Def_HeckeSevenEighths
import Definitions.hex_18.hex_20.Def_OAIHecke78B027
set_option autoImplicit false

namespace RH.Transport.PhysicalHigh

noncomputable section
open scoped Classical BigOperators Topology ContDiff
open Filter Set
open OAI OAI.SevenEighths
open ProbeFinalAssembly
open ProbeHighRowFamily
open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary
open ProbeRaySlots HeckeDetectorPhysicalSelection HeckeDetectorAmplitudeFirst HeckeDetectorFiberPartition
open PrincipalMellinResidues PrincipalSignalComparison ProbePrincipalResidueActual
local notation "O" => HeckeFamily.O
variable (M : Ideal O) [NeZero M]
variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤ H)

local instance instFiniteQuotientOIdeal_transport_highProbe : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)
theorem actual_high_probe_from_raw_moments_at_08749570697994 (N : ℕ) (e eps c b A R dmin dmax rmin τ ε κ cost mesh margin loss : ℝ)
    (he : 0< e) (he1 : e<1/1000) (heps : 0< eps) (hc : 0< c) (hcb : c≤ b) (hA : 0≤ A)
    (hR : 0≤ R) (hdmin : 0< dmin) (hdmax : 0≤ dmax) (hdRange : dmin≤ dmax) (hrmin : 0< rmin)
    (hτ : 0< τ) (hε : 0< ε) (hκ : 0< κ) (hcost : 0≤ cost) (hmesh : 0< mesh)
    (hbudget : 8*e*R+κ≤ ε) (hgap : ε< rmin*mesh) (hmargin : 0< margin)
    (hheight : 2*τ< dmin*cost) (hloss : τ*(2+4*eps)< loss)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hfirst : FirstTail (4*e) S)
    (hmax : ∀P∈S,P.IsMaximal)
    (ell : Fin N→ℝ) (hell : Function.Injective ell)
    (hello : ∀j,dmax*rmin≤ ell j) (hellhi : ∀j,ell j≤ dmin*R)
    (W : Fin N→ℝ→ℝ)
    (hWs : ∀j,Function.support (W j)⊆Ioo c b) (hW : ∀j,ContDiff ℝ ∞ (W j)) (hWB : ∀j t,0≤ W j t ∧ W j t≤ A)
    (hcompact : ∀j,HasCompactSupport (W j)) (hne : ∀j,W j≠0)
    (hellsum : ∑j,ell j=(RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)))
    (hsupply : (7/37:ℝ)*dmax≤ (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ))) (hdmax1 : dmax≤1) (hε1 : ε≤1/1000) (hκ1 : κ≤1)
    (hτzero : τ< dmin/2) (hτheight : 4*τ< dmin*cost)
    (hwbudget : 12*e*((22:ℝ)+2)+8*κ+2*cost≤ ε/2)
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφp : tsupport φ⊆Ioi 0) (hφ0 : ∀y,0≤ φ y) (hφne : φ≠0)
    (a₀ b₀ B₀ : ℝ) (ha₀ : 0< a₀) (hab₀ : a₀≤ b₀) (hB₀ : 0< B₀)
    (hφs : Function.support φ⊆Ioo a₀ b₀) (hφB : ∀y,φ y≤ B₀)
    (εm ν logCost heightCost momentCost : ℝ)
    (hεm : 0< εm) (hν : 0< ν)
    (hlog : 0< logCost) (hMomentHeight : τ< heightCost)
    (μ saving : ℝ) (hμ : 0≤ μ)
    (hfinal : (159*ε+εm+R+7*ν)+μ+
      (26*e+(N+8)*eps+loss+mesh*(RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)))+(logCost+heightCost+momentCost)+saving≤3/4000000000000)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0< a0) (ha1 : 0< a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (hr0 : ∀y,(W0 y).im=0) (hr1 : ∀y,(W1 y).im=0)
    (hp0 : ∀y,0≤(W0 y).re) (hp1 : ∀y,0≤(W1 y).re) (hn0 : W0≠0) (hn1 : W1≠0)
    (nu : ℝ) (hnu : 0< nu)
    (dyadCost : ℝ) (hdyadCost : 0< dyadCost)
    (hdmin1 : dmin<1/100) (hconductor : ((1 + 3 * (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) + (192821 / 1562500 : ℝ)) / 2)+(1 / 8000000000000 : ℝ)+2*margin≤ dmax)
    (hmuMargin : 2*margin≤ μ)
    (hβ : ((11 : ℝ) / 12 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) / 4)≤ HeckeZeroSupremum.beta)
    (hceiling : HeckeZeroSupremum.beta≤7/8)
    (sigma : ℝ) (hsigma : 0< sigma)
    (hgeometric : sigma+8*e+nu≤1/20) (hprincipal : sigma+nu≤1/4000)
    (hwindow : sigma+e≤ ((11 : ℝ) / 12 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) / 4)*(dmax*rmin))
    (hfloorbudget : 26*e+(N+8)*eps+loss+mesh*(RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ))+nu+sigma≤1/200)
    (hcentral : sigma+nu+dyadCost≤ saving) (counts : CountParameters M H εm) :
    letI : NeZero (∏P∈S,P) := ⟨fixedPrimeProduct_ne_zero S hS.prime⟩
    ∃n : ℕ,0< n ∧ ∃C : ℝ,
      0< C ∧
    ∀η : Character,∃Ct : ℝ,0< Ct ∧ ∀ᶠZ : ℝ in atTop,
      let Yp := fun j=>Z^(ell j)
      let T := fun j=>pool (RayQuotient.identityClass M H) S c b (Yp j)
      let _hT := nonfloorPoolOutside M H S N c b Yp
      let WC : Fin N→ℝ→ℂ := fun j y=>(W j y:ℂ)
      let normer := sourceResidueConstant W0 W1 (∏P∈S,P)*
        (Probe.principalScalar Finset.univ Z (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) (slotMass T (residueWeights W Yp)) : ℂ)
      normer≠0 ∧ ∃idx grid : FreeRow→ℕ,
      (∀u,1 ≤ idx u ∧ idx u ≤ n ∧ grid u ≤ ⌊(49/100:ℝ)/e⌋₊ ∧
        ((3*idx u+1:ℕ):ℝ)*Z^τ+Z^τ/2≤(3*idx u+2:ℕ)*Z^τ) ∧
      (∀u, let a : ℝ := 51/100+e*grid u
        (51/100:ℝ)≤ a ∧ a≤1 ∧
        a≤ detectorMaximum (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u)) (3*idx u*Z^τ) ∧
        detectorMaximum (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u)) (3*idx u*Z^τ)< a+e ∧
        detectorMaximum (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u)) (3*(idx u+1:ℕ)*Z^τ)< a+2*e ∧
        (51/100< a → ∃j s,LFunction (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u) j) s=0 ∧
          ¬((sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u) j).residue=1 ∧ s=1) ∧
          a≤ s.re ∧ s.re< a+e ∧ |s.im|≤3*idx u*Z^τ)) ∧
      (∀u∈rowBand (Z^(1/100:ℝ)) (Z^(((1 + 3 * (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) + (192821 / 1562500 : ℝ)) / 2)+(1 / 8000000000000 : ℝ))),
        (calibrationForSet S hmax).residueMonoid u.val≠0 →
        (∀θ,(rayCubeFamily M H hH u θ).residue≠1) ∧
        (∀θ,(rayCubeFamily M H hH u θ).modulus.absNorm≤
          conductorConstant*M.absNorm*(Ideal.span {u.val}:Ideal O).absNorm) ∧
        ∀hnp : ∀θ,(rayCubeFamily M H hH u θ).residue≠1,
        HeckeDetectorZeros.zeroMaximum (rayCubeFamily M H hH u) hnp
          (3*(idx u+1:ℕ)*Z^τ)<(51/100:ℝ)+e*grid u+2*e) ∧
      let rows := supportedNonfloorRows S hmax (rowBand (Z^(1/100:ℝ)) (Z^(((1 + 3 * (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) + (192821 / 1562500 : ℝ)) / 2)+(1 / 8000000000000 : ℝ)))) grid
      ∀C0 : ℝ,0≤ C0 →
      (∀k∈smallDyadicIndices (Z^(((1 + 3 * (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) + (192821 / 1562500 : ℝ)) / 2)+(1 / 8000000000000 : ℝ))),∀i∈Finset.range (n+1),∀j∈Finset.range (⌊(49/100:ℝ)/e⌋₊+1),
        let rows' := cubeBinRows (rows∩dyadicRows 1 k) idx grid i j
        rows'.Nonempty → ∀t : HeightSpace,
        ((|t.1.1|≤(3*i+1:ℕ)*Z^τ ∧ |t.2|≤(3*i+1:ℕ)*Z^τ) ∧ |t.1.2|≤(3*i+1:ℕ)*Z^τ) →
        SourceMomentsAt M H hH S hS.prime η rows' ell WC Z
          (sourceDyadConductor Z margin k) (51/100+e*j) ε τ dmax b R mesh i
          ((17/50:ℂ)+t.1.2*Complex.I) 0
          (if 2*(51/100+e*j)-1≤5/6 then counts.cB else counts.cH)
          (if 2*(51/100+e*j)-1≤5/6 then counts.kB else counts.kH)
          (C0*Z^momentCost) (Z^heightCost) εm) →
      ‖compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1
          (fun j=>canonicalSlotSupport (T j)) WC Yp (Z^((1 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) - (192821 / 1562500 : ℝ)) / 2)) (Z^((1 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) + (192821 / 1562500 : ℝ)) / 2)) Z/normer-
        HeckeSignal.signal (η.excludePrimes S hS.prime) (sourceCorrection η S) ((fun x : ℝ => x + ((1 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) - (192821 / 1562500 : ℝ)) / 2) / 2 - 1 + ((1 + 3 * (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) + (192821 / 1562500 : ℝ)) / 2) / 6) 0) Z‖≤
        (Ct+C*C0*(η.modulus.absNorm:ℝ)^(2*eps))*Z^((fun x : ℝ => x + ((1 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) - (192821 / 1562500 : ℝ)) / 2) / 2 - 1 + ((1 + 3 * (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) + (192821 / 1562500 : ℝ)) / 2) / 6) HeckeZeroSupremum.beta-sigma) := by sorry

end
end RH.Transport.PhysicalHigh
