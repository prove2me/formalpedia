-- Prove2me | Theorems.hex_5a.hex_01.Thm_UpperTheory_V_Ws_Po_compL
-- name    : UpperTheory.V.Ws.Po.compL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:10:11.711284+00:00
-- url     : https://prove2.me/theorems/5a01ace3-f38a-5f29-b367-fabcb1c5df97
-- title:
--   Po: comp L
-- statement:
--   The Po construction uses the comp L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/PolynomialTori/ClosedOfSet.lean#L275-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/PolynomialTori/ClosedOfSet.lean#L275-L285

import Definitions.hex_d2.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ResidueCharMemLevelPrimes
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_5b.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OnCompSelf
import Definitions.hex_22.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OnCompMap
import Definitions.hex_f9.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpChartL
import Definitions.hex_e3.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpChartP
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CompKer
import Definitions.hex_c1.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PhiCond
import Definitions.hex_c3.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DecEmb
import Definitions.hex_99.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivLift
import Definitions.hex_a6.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivCond
import Definitions.hex_c6.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_PolynomialTori_ClosedOfSet
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Po
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [hl : Fact l.Prime] {c : Coef l} (D : Raw Ω c)

theorem UpperTheory.V.Ws.Po.compL (hD : D.Good) (hP : Loc.LocalPublishedTheorems) :
    ∃ (U : Type) (_ : CommRing U) (_ : Algebra c.O U) (_ : IsCO c.O U) (ρ : Lift c.O (D.rbarAt l) U) (J : Ideal U),
      Represents D.condL ρ ∧ ∀ (C : Type) [CommRing C] [Algebra c.O C] [IsCO c.O C] (f : U →ₐ[c.O] C),
        OnComp D.condL (D.r0At l) (ρ.map f) ↔ J ≤ RingHom.ker f := by sorry
