-- Prove2me | Theorems.hex_cc.hex_22.Thm_GlobalTheory_TwFam_AdicSum_thickMap_fst
-- name    : GlobalTheory.TwFam.AdicSum.thickMap_fst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:34:21.023026+00:00
-- url     : https://prove2.me/theorems/cc2235a6-b2e7-541f-97e0-e63e046e9fd6
-- title:
--   Adic Sum: thick Map fst
-- statement:
--   The Adic Sum construction uses the thick Map fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdicSumTwistedSectionFamilyTendsToZero.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdicSumTwistedSectionFamilyTendsToZero.lean#L48-L50

import Mathlib
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_8a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSectionLinearCombinationOfCompatibleThicke
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_0e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdicSumTwistedSectionFamilyTendsToZero
import Theorems.hex_3a.hex_15.Thm_GlobalTheory_BaseExpansionExists_thickMap_fst
import Theorems.hex_77.hex_17.Thm_GlobalTheory_FormalTower_thickMap_fst
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_d8.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_thickMap_fst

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
open GlobalTheory GlobalTheory.TwFam GlobalTheory.TwFam.AdicSum
variable {R : Type} [CommRing R] [IsDomain R]
omit [IsDomain R]

theorem GlobalTheory.TwFam.AdicSum.thickMap_fst (I : Ideal R) (e : ℕ) (G : Over (Spec (CommRingCat.of R))) :
    thickMap R I e G ≫ pullback.fst G.hom (thick R I (e + 1)) = pullback.fst G.hom (thick R I e) := by sorry
