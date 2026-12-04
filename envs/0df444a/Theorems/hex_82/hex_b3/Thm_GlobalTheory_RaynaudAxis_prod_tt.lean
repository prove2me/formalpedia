-- Prove2me | Theorems.hex_82.hex_b3.Thm_GlobalTheory_RaynaudAxis_prod_tt
-- name    : GlobalTheory.RaynaudAxis.prod_tt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:47.070345+00:00
-- url     : https://prove2.me/theorems/82b32bc7-7c65-51f5-8416-e8ee7000dbe3
-- title:
--   Raynaud Axis: prod tt
-- statement:
--   The Raynaud Axis construction uses the prod tt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubWeilOneOfTrivPull.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubWeilOneOfTrivPull.lean#L44-L46

import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_40.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubWeilOneOfTrivPull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.UU GlobalTheory.LN GlobalTheory.Raynaud IsLocalRing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RaynaudAxis
variable {S : Scheme.{0}} {G H : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H]

theorem GlobalTheory.RaynaudAxis.prod_tt (i : H ⟶ G) {Y : Over S} (p : Y ⟶ H) {U : Type} [CommGroup U] (h : (Y.left ⟶ G.left) → U) :
    ∏ k : PUnit, h ((fun _ : PUnit => p.left ≫ i.left) k) ^ ((fun _ : PUnit => (1 : ℤ)) k) = h (p ≫ i).left := by sorry
