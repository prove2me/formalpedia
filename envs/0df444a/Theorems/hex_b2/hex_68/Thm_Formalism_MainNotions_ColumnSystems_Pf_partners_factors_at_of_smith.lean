-- Prove2me | Theorems.hex_b2.hex_68.Thm_Formalism_MainNotions_ColumnSystems_Pf_partners_factors_at_of_smith
-- name    : Formalism.MainNotions.ColumnSystems.Pf.partners_factors_at_of_smith
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:07:08.727189+00:00
-- url     : https://prove2.me/theorems/b268f93b-30ff-590a-b927-089adbcdf735
-- title:
--   Pf: partners factors at of smith
-- statement:
--   The Pf construction uses the partners factors at of smith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PartnersFactorsOfKernelSmith.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PartnersFactorsOfKernelSmith.lean#L121-L126

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.ColumnSystems.Pf.partners_factors_at_of_smith {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc : ℝ} (hSm : SmithAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc)
    (hCn : CountSmithAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc) : PartnersToFactorsAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc := by sorry
