-- Prove2me | Theorems.hex_b5.hex_33.Thm_P2M_Formalism_MainNotions_BridgeLemma__plane_mass_le_height_pow_d114f87f6dc3
-- name    : P2M_Formalism_MainNotions_BridgeLemma__plane_mass_le_height_pow_d114f87f6dc3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:00:05.31828+00:00
-- url     : https://prove2.me/theorems/b533ff23-6c8c-5562-98e7-84166807bf0c
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  plane mass le height pow d114f87f6dc3: P2 M Formalism Main Notions Bridge Lemma  plane mass le height pow d114f87f6dc3
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  plane mass le height pow d114f87f6dc3 construction uses the P2 M Formalism Main Notions Bridge Lemma  plane mass le height pow d114f87f6dc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FamilyGenusBoundOfSiegelRatio.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FamilyGenusBoundOfSiegelRatio.lean#L27-L41

import Definitions.hex_9e.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_TraceInnerPosOfOrthonormalPair
import Definitions.hex_ef.hex_1a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExistsSmallMemFractionalIdeal
import Definitions.hex_8f.hex_8c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ProdNormEmbeddingsEqAbsNorm
import Definitions.hex_8b.hex_57.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PlaneMassBoundOfFacts
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_37.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyGenusBoundOfSiegelRatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_MainNotions_BridgeLemma__plane_mass_le_height_pow_d114f87f6dc3 (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C : ℝ)
    (hC : 55 * max 1 (1 / Cl) ≤ C ^ 2) (hH : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT) : UnitaryVolumeMass.Mass2At D large₂ C := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«plane_mass_le_height_pow» := P2M_Formalism_MainNotions_BridgeLemma__plane_mass_le_height_pow_d114f87f6dc3
