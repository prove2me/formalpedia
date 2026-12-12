-- Prove2me | Theorems.hex_b8.hex_1e.Thm_GlobalTheory_Mum_Two_JRep_cmp
-- name    : GlobalTheory.Mum.Two.JRep.cmp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:11:15.010617+00:00
-- url     : https://prove2.me/theorems/b81e9cda-206e-557c-9e1b-345fd06e3b50
-- title:
--   JRep: cmp
-- statement:
--   The JRep construction uses the cmp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionMapWelldefinedAdditiveCharacters.lean#L96-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionMapWelldefinedAdditiveCharacters.lean#L96-L116

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_d8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformizationEndomorphismCalculus
import Definitions.hex_45.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionMapWelldefinedAdditiveCharacters
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_f4.hex_c1.Thm_GlobalTheory_FrameCmp_Bas_cmp
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Two
variable {R : Type} [CommRing R] [IsDomain R] {D₁ D₂ : DegPre R}
open FreeAbelianGroup
variable {T₀ : Over (Sp R)}

theorem GlobalTheory.Mum.Two.JRep.cmp {b : D₁.P.A ⟶ D₂.P.A} {p : D₁.X} {χ : D₂.X} {u : LB.Gen (CmpLB D₁ D₂ b p χ)} (hu : u.IsGen)
    (x : T₀ ⟶ D₁.P.A) :
    JRep (of (cP D₁ T₀ p * x) - of (cP D₁ T₀ p) - of x + of 1,
        - of (cP D₂ T₀ χ * (x ≫ b)) + of (cP D₂ T₀ χ) + of (x ≫ b) - of 1)
      fun _ ρ z J => val u (ρ ≫ x).left z J := by sorry
