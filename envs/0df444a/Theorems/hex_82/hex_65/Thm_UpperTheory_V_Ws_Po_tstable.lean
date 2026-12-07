-- Prove2me | Theorems.hex_82.hex_65.Thm_UpperTheory_V_Ws_Po_tstable
-- name    : UpperTheory.V.Ws.Po.tstable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:11:44.172917+00:00
-- url     : https://prove2.me/theorems/8265cbff-9570-5166-b4ff-98dbb89940d4
-- title:
--   Po: tstable
-- statement:
--   The Po construction uses the tstable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/PolynomialTori/ClosedOfSet.lean#L126-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/PolynomialTori/ClosedOfSet.lean#L126-L151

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
variable {O : Type} [CommRing O] [IsLocalRing O] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {rbar : Γ →* GradeZeroInterpolatingElement.M4 (ResidueField O)}

theorem UpperTheory.V.Ws.Po.tstable {P : Cond O rbar} {R : Type} [CommRing R] [Algebra O R] [IsCO O R] {ρ : Lift O rbar R}
    (hrep : Represents P ρ)
    (hP : ∀ (R' : Type) [CommRing R'] [Algebra O R'] [IsCO O R'] (r r' : Lift O rbar R') (s : R'ˣ × R'ˣ),
      res O R' s.1 = 1 → res O R' s.2 = 1 → (∀ g, r'.hom g = tconj s (r.hom g)) → P R' r → P R' r') : ρ.TStable _root_.UpperTheory.V.GradeZeroInterpolatingElement.w4 := by sorry
