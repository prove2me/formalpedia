-- Prove2me | Theorems.hex_c5.hex_73.Thm_GlobalTheory_BCT_UnitStable_twConj_of_norm_eq
-- name    : GlobalTheory.BCT.UnitStable.twConj_of_norm_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:21:24.19216+00:00
-- url     : https://prove2.me/theorems/c57309d5-d7b5-56b1-95e0-f2df08fe0bbf
-- title:
--   Unit Stable: tw Conj of norm eq
-- statement:
--   The Unit Stable construction uses the tw Conj of norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableTwistedOrbitalUnitAlmostAll.lean#L108-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableTwistedOrbitalUnitAlmostAll.lean#L108-L189

import Mathlib
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
import Definitions.hex_bb.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSphericalUnitStatement
import Definitions.hex_c8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomialsStatement
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_f6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedQuadraticDatumAtInertPlace
import Definitions.hex_46.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqFixedUnitHenselian
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormEqXModMonicOfAdicCompleteInvolution
import Definitions.hex_05.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CyclicVectorOfSeparableCharpolyField
import Definitions.hex_db.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CyclicVectorSemilocalOfCyclicVectorField
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_66.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalUnitAlmostAll
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory.BCT
open Matrix
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.UnitStable
variable {O : Type} [CommRing O] {n : ℕ}

theorem GlobalTheory.BCT.UnitStable.twConj_of_norm_eq [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [Finite (O ⧸ IsLocalRing.maximalIdeal O)] (c : O →+* O) (hc : ∀ x, c (c x) = x)
    (hm : ∀ x ∈ IsLocalRing.maximalIdeal O, c x ∈ IsLocalRing.maximalIdeal O) (hω : ∃ ω, IsUnit (ω - c ω))
    (y z : GL (Fin n) O) (hs : (y * thetaGL n c y).val.charpoly.Separable)
    (h : z * thetaGL n c z = y * thetaGL n c y) : ∃ g, z = g⁻¹ * y * thetaGL n c g := by sorry
