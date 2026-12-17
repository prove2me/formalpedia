-- Prove2me | Theorems.hex_4e.hex_bf.Thm_P2M_GlobalTheory_MatUnitIdem_prod_comp__ccab09995d35
-- name    : P2M_GlobalTheory_MatUnitIdem_prod_comp__ccab09995d35
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:26:02.90168+00:00
-- url     : https://prove2.me/theorems/4ebf0d73-5f68-5846-9f06-17395c63a31a
-- title:
--   P2 M Global Theory Mat Unit Idem prod comp  ccab09995d35: P2 M Global Theory Mat Unit Idem prod comp  ccab09995d35
-- statement:
--   The P2 M Global Theory Mat Unit Idem prod comp  ccab09995d35 construction uses the P2 M Global Theory Mat Unit Idem prod comp  ccab09995d35 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerOfMatrixUnitsIdempotentSplit.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerOfMatrixUnitsIdempotentSplit.lean#L23-L26

import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDirectFactorOfIdempotentStatement
import Definitions.hex_03.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLineBundleEighthPowerIsoPowStatement
import Definitions.hex_1d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtensionHolds
import Definitions.hex_20.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerOfMatrixUnitsIdempotentSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.MatUnitIdem
variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]

theorem P2M_GlobalTheory_MatUnitIdem_prod_comp__ccab09995d35 {X M N : C} [MonObj M] [IsCommMonObj M] [MonObj N] [IsCommMonObj N] {J : Type*}
    (s : Finset J) (g : J → (X ⟶ M)) (f : M ⟶ N) [IsMonHom f] :
    (∏ l ∈ s, g l) ≫ f = ∏ l ∈ s, g l ≫ f := by sorry

alias «GlobalTheory».«MatUnitIdem».«prod_comp'» := P2M_GlobalTheory_MatUnitIdem_prod_comp__ccab09995d35
