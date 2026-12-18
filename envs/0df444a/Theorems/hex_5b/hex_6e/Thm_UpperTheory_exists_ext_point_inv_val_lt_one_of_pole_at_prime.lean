-- Prove2me | Theorems.hex_5b.hex_6e.Thm_UpperTheory_exists_ext_point_inv_val_lt_one_of_pole_at_prime
-- name    : UpperTheory.exists_ext_point_inv_val_lt_one_of_pole_at_prime
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T06:52:00.123991+00:00
-- url     : https://prove2.me/theorems/5b6e33e6-5fb5-5002-b912-85648d455ab3
-- title:
--   Upper Theory: exists ext point inv val lt one of pole at prime
-- statement:
--   The Upper Theory construction uses the exists ext point inv val lt one of pole at prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsExtPointInvValLtOneOfPoleAtPrime.lean#L29-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsExtPointInvValLtOneOfPoleAtPrime.lean#L29-L52

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_77.hex_18.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteTypeDomainExtensionPoint
import Definitions.hex_4a.hex_b1.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsExtPointInvValLtOneOfPoleAtPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical

theorem UpperTheory.exists_ext_point_inv_val_lt_one_of_pole_at_prime :
    ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (F' : Type) [Field F'] [NumberField F'] (ε : F →+* F') (O : ValuationSubring F') [IsDiscreteValuationRing O] (b : 𝓞 F →+* O), IsUp v ε O b → ∀ (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra O A] [Algebra.FiniteType O A] [CharZero A] (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (𝔭 : Ideal A), 𝔭.IsPrime → (∀ a ∈ maximalIdeal O, algebraMap O A a ∈ 𝔭) → ∀ f : K, (∀ s c : A, algebraMap A K s * f = algebraMap A K c → s ∈ 𝔭) → ∀ g : A, g ≠ 0 → ∃ (e : TrueGeo.Ext v) (φ : A →+* e.O) (t : e.O), (∀ a : 𝓞 F, ((φ (algebraMap O A (b a)) : e.O) : AlgebraicClosure F) = algebraMap F (AlgebraicClosure F) (algebraMap (𝓞 F) F a)) ∧ φ g ≠ 0 ∧ e.w (t : AlgebraicClosure F) < 1 ∧ ∀ s c : A, algebraMap A K s * f⁻¹ = algebraMap A K c → φ s * t = φ c := by sorry
