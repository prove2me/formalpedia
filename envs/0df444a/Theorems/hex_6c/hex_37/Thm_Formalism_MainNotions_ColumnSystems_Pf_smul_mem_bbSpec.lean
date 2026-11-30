-- Prove2me | Theorems.hex_6c.hex_37.Thm_Formalism_MainNotions_ColumnSystems_Pf_smul_mem_bbSpec
-- name    : Formalism.MainNotions.ColumnSystems.Pf.smul_mem_bbSpec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:13:23.559314+00:00
-- url     : https://prove2.me/theorems/6c375b53-b5b4-5e97-92a7-a2a4e86abcb1
-- title:
--   Pf: smul mem bb Spec
-- statement:
--   The Pf construction uses the smul mem bb Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TotalDegreeEplus.lean#L48-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TotalDegreeEplus.lean#L48-L62

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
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
open Formalism.MainNotions.G MvPolynomial
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.ColumnSystems.Pf.smul_mem_bbSpec (p : ℕ) {σ : Type*} (sp : ℕ) (F : MvPolynomial σ (KK O)) (s : O)
    (h : ∀ μ ∈ F.support, IsLocalization.IsInteger O (s • F.coeff μ)) : s • F ∈ bbSpec O p σ sp := by sorry
