-- Prove2me | Theorems.hex_86.hex_52.Thm_RH_Transport_PhysicalTail_transport_canonical_probe_minus_central_at_08749570697994
-- name    : RH.Transport.PhysicalTail.transport_canonical_probe_minus_central_at_08749570697994
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T17:48:40.911477+00:00
-- url     : https://prove2.me/theorems/86523641-4f9b-44d1-8622-57141ad4333b
-- title:
--   Retuned canonical probe after subtracting the central class
-- statement:
--   The physical canonical probe minus its central term has the stated two-term tail bound at the retuned parameter. The result retains the support, smooth-weight and saving hypotheses of the canonical probe.
-- source:
--   https://prove2.me/theorems/46e66f1e-1703-4eb1-bf87-7d4008d868b5

import Mathlib
import Definitions.hex_2d.hex_47.Def_HeckeSevenEighths
import Definitions.hex_55.hex_f5.Def_OAIHecke78B008
import Definitions.hex_84.hex_e8.Def_OAIHecke78B016
import Definitions.hex_9f.hex_09.Def_OAIHecke78B019
import Definitions.hex_33.hex_5f.Def_OAIHecke78B021
import Definitions.hex_5d.hex_0d.Def_OAIHecke78B022
import Definitions.hex_12.hex_6c.Def_OAIHecke78B023
import Definitions.hex_4e.hex_4a.Def_OAIHecke78B024
import Definitions.hex_0d.hex_be.Def_OAIHecke78B026
import Definitions.hex_18.hex_20.Def_OAIHecke78B027
import Definitions.hex_90.hex_13.Def_OAIHecke78B028
import Definitions.hex_b0.hex_87.Def_Transport_Geometry
import Definitions.hex_76.hex_10.Def_Transport_LocalBounds
import Definitions.hex_97.hex_bb.Def_Transport_SupportedMass
set_option autoImplicit false

namespace RH.Transport.PhysicalTail

noncomputable section

open scoped Classical BigOperators

open MeasureTheory Set

open OAI OAI.SevenEighths

open ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary CompletedGauss

local notation "O" => HeckeFamily.O

theorem transport_canonical_probe_minus_central_at_08749570697994 (K : ℕ) (e δ a b B ζ saving : ℝ)
    (he : 0< e) (he' : e<1/1000) (hδ : 0< δ) (hδ' : δ≤1/2) (hζ : 0< ζ)
    (ha : 0< a) (hb : 0< b) (hB : 0≤ B) (hβ : ((11 : ℝ) / 12 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) / 4)≤ HeckeZeroSupremum.beta)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (1/4) S)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0< a0) (ha1 : 0< a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1) :
    ∃C : ℝ,0< C ∧ ∀(η : Character) (Z : ℝ),1≤ Z →
      ∀(T : Fin K→Finset HeckeInverseAmplification.PrimeIdeal) (_hT : ∀i P,P∈T i→P.val∉S),
      (∀P:(∀i,T i),Function.Injective (fun i=>(P i).val)) →
      ∀length : Fin K→ℝ,(∀i,0≤ length i) → (∑i,length i)=(RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) →
      ∀W : Fin K→ℝ→ℂ,(∀i,Function.support (W i)⊆Icc a b) → (∀i y,‖W i y‖≤ B) →
      ‖compensatedPhysicalProbe η (calibrationForSet S hmax) W0 W1
          (fun i=>canonicalSlotSupport (T i)) W (fun i=>Z^(length i)) (Z^((1 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) - (192821 / 1562500 : ℝ)) / 2)) (Z^((1 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) + (192821 / 1562500 : ℝ)) / 2)) Z-
        principalPhysicalPool η S T W (fun i=>Z^(length i)) W0 W1 (Z^((1 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) - (192821 / 1562500 : ℝ)) / 2)) (Z^((1 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) + (192821 / 1562500 : ℝ)) / 2)) Z-
        finitePhysicalRows S hmax η (rowBand (Z^(1/100:ℝ)) (Z^(((1 + 3 * (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) + (192821 / 1562500 : ℝ)) / 2)+ζ))) T W (fun i=>Z^(length i))
          W0 W1 (Z^((1 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) - (192821 / 1562500 : ℝ)) / 2)) (Z^((1 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) + (192821 / 1562500 : ℝ)) / 2)) Z‖≤
        C*(η.modulus.absNorm:ℝ)^δ*(Z^((fun x : ℝ => x + ((1 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) - (192821 / 1562500 : ℝ)) / 2) / 2 - 1 + ((1 + 3 * (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) + (192821 / 1562500 : ℝ)) / 2) / 6) HeckeZeroSupremum.beta-1/20+8*e)+Z^(-saving)) := by sorry

end

end RH.Transport.PhysicalTail
