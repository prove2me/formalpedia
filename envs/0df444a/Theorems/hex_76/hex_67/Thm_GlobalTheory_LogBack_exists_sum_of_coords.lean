-- Prove2me | Theorems.hex_76.hex_67.Thm_GlobalTheory_LogBack_exists_sum_of_coords
-- name    : GlobalTheory.LogBack.exists_sum_of_coords
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:59:14.41787+00:00
-- url     : https://prove2.me/theorems/76679395-aac9-5145-8136-ef7544493f9a
-- title:
--   Log Back: exists sum of coords
-- statement:
--   The Log Back construction uses the exists sum of coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogVectorFieldMemMaxIdealSmulOfVanishing.lean#L108-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogVectorFieldMemMaxIdealSmulOfVanishing.lean#L108-L148

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_4c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopLePreimageOfClosedPoint
import Definitions.hex_3e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogVectorFieldBasisToroidalModelSnc
import Definitions.hex_c8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulEqLogDerivationExtendLocalizationAw
import Definitions.hex_67.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulEqOfLogDerivationExtendEq
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_59.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogVectorFieldMemMaxIdealSmulOfVanishing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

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
open GlobalTheory GlobalTheory.LogBack
open IsLocalRing GlobalTheory.LogDerProj GlobalTheory.LogBasis

theorem GlobalTheory.LogBack.exists_sum_of_coords {K B R : Type} [Field K] [CharZero K] [CommRing B] [Algebra K B] [IsNoetherianRing B]
    [CommRing R] (I : Ideal R) {n m : ℕ} (z : Fin n → B) (bΩ : Module.Basis (Fin n) B Ω[B⁄K])
    (hb : ∀ i, bΩ i = KaehlerDifferential.D K B (z i)) (e : Fin m → Fin n) (he : Function.Injective e)
    (ψ : B →+* R) (D : Derivation ℤ B B) (hD : D ∈ logSub (algebraMap K B) (Ideal.span {∏ i, z (e i)}))
    (h0 : ∀ r, ψ (D r) ∈ I) (h1 : ∀ i c, D (z (e i)) = c * z (e i) → ψ c ∈ I) :
    ∃ (g : Fin n → B) (v : Fin n → Derivation ℤ B B), (∀ k, ψ (g k) ∈ I) ∧
      (∀ k, v k ∈ logSub (algebraMap K B) (Ideal.span {∏ i, z (e i)})) ∧ D = ∑ k, g k • v k := by sorry
