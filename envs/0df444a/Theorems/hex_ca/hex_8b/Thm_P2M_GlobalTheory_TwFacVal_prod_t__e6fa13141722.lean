-- Prove2me | Theorems.hex_ca.hex_8b.Thm_P2M_GlobalTheory_TwFacVal_prod_t__e6fa13141722
-- name    : P2M_GlobalTheory_TwFacVal_prod_t__e6fa13141722
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:38:32.32878+00:00
-- url     : https://prove2.me/theorems/ca8b6b9a-edf0-571e-b482-bd940c291d58
-- title:
--   P2 M Global Theory Tw Fac Val prod t  e6fa13141722: P2 M Global Theory Tw Fac Val prod t  e6fa13141722
-- statement:
--   The P2 M Global Theory Tw Fac Val prod t  e6fa13141722 construction uses the P2 M Global Theory Tw Fac Val prod t  e6fa13141722 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedTwistedFactorValueAtLatticePoint.lean#L68-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedTwistedFactorValueAtLatticePoint.lean#L68-L80

import Mathlib
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_8f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniformizationEndomorphismOfLinear
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_97.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValPowGen
import Definitions.hex_1b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedTwistedFactorValueAtLatticePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.TwFam
noncomputable section
open GlobalTheory GlobalTheory.TwFacVal
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {T B : Over (Spec (CommRingCat.of R))}

theorem P2M_GlobalTheory_TwFacVal_prod_t__e6fa13141722 (a : D.P.A ⟶ D.P.A) (n j : ℤ) (β : D.X) (ρ : B ⟶ D.P.A) {U : Type} [CommGroup U]
    (h : (B.left ⟶ D.P.A.left) → U) : ∏ i, h (ρ.left ≫ tφ D a β i) ^ tε n j i =
      h ρ.left ^ (n - 1) * h (ρ * DVR.cP D B β).left * (h (DVR.cP D B β).left)⁻¹ * h (1 : B ⟶ D.P.A).left *
        h (ρ ≫ a).left ^ j := by sorry

alias «GlobalTheory».«TwFacVal».«prod_tφ» := P2M_GlobalTheory_TwFacVal_prod_t__e6fa13141722
