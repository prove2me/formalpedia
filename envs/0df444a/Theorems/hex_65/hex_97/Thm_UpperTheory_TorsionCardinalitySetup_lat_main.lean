-- Prove2me | Theorems.hex_65.hex_97.Thm_UpperTheory_TorsionCardinalitySetup_lat_main
-- name    : UpperTheory.TorsionCardinalitySetup.lat_main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:18:17.96397+00:00
-- url     : https://prove2.me/theorems/65977ad9-7701-5a48-917e-06b02e94f237
-- title:
--   Torsion Cardinality Setup: lat main
-- statement:
--   The Torsion Cardinality Setup construction uses the lat main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L390-L502
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceIdentityOfTjElement.lean#L390-L502

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmulStatement
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromPStatement
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmulStatement
import Definitions.hex_35.hex_d5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TraceIdentityOfTjElement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9e.hex_6d.Thm_GlobalTheory_CxPts_ev_add
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo
open scoped TensorProduct
open UpperTheory UpperTheory.TorsionCardinalitySetup
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p} (L : Link D G)

theorem UpperTheory.TorsionCardinalitySetup.lat_main (q : ℕ) (r : ℤ) (𝔴 : Ideal (𝓞 D.F)) (i : ℕ) (h₀ u : G.GAf) (hA : AtPrime D q r 𝔴)
    (hT : IsTjElt L q r 𝔴 i h₀) (hI : Integ L h₀) (hu : u ∈ L.KN 1) (M : ℕ) (hMe : M = Ideal.absNorm 𝔴 ^ i) (hM0 : 0 < M)
    (hMp : M.Coprime p) {P : Type} [Group P] (ev : D.La → P) (act : 𝓞 D.F → P → P) (Kp : P → Prop)
    (ev_add : ∀ x y, ev (x + y) = ev x * ev y)
    (ev_lin : ∀ c x, ev (algebraMap (𝓞 D.F) D.O c • x) = act c (ev x))
    (ev_ker : ∀ x, ev x = 1 → ∃ y, x = M • y)
    (ev_ker' : ∀ y, ev (M • y) = 1)
    (ev_K : ∀ x, Kp (ev x) ↔ ∃ v ∈ LaHat D, L.actG (h₀ * u) (inAf D x) = M • v)
    (K_ev : ∀ g, Kp g → ∃ x, g = ev x) :
    (∀ g, Kp g → (∃ e : ℕ, ∀ x ∈ uId D q r ^ e, act x g = 1) → ∀ y ∈ 𝔴, act y g = 1) ∧
    Nat.card {g // Kp g ∧ ∀ y ∈ 𝔴, act y g = 1} = Ideal.absNorm 𝔴 ^ i := by sorry
