-- Prove2me | Theorems.hex_a2.hex_95.Thm_P2M_Formalism_MainNotions_BridgeLemma__plane_mass_bound_of_facts_65395416a40b
-- name    : P2M_Formalism_MainNotions_BridgeLemma__plane_mass_bound_of_facts_65395416a40b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:00:28.569136+00:00
-- url     : https://prove2.me/theorems/a2953df2-bb9b-5961-8a1a-b0a2f7861869
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  plane mass bound of facts 65395416a40b: P2 M Formalism Main Notions Bridge Lemma  plane mass bound of facts 65395416a40b
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  plane mass bound of facts 65395416a40b construction uses the P2 M Formalism Main Notions Bridge Lemma  plane mass bound of facts 65395416a40b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/PlaneMassBoundOfFacts.lean#L51-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/PlaneMassBoundOfFacts.lean#L51-L83

import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_50.hex_90.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusOrthonormalIntegralUnimodular
import Definitions.hex_f9.hex_64.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_MassPowLeExpRpow
import Definitions.hex_8b.hex_57.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PlaneMassBoundOfFacts
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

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

theorem P2M_Formalism_MainNotions_BridgeLemma__plane_mass_bound_of_facts_65395416a40b (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C B₁ : ℝ)
    (hA : ShortVectorEveryPlace D.host.E B₁) (hB : SecondOrthogonalVector D.host.E) (hCt : PlaneClassCount D.host.E)
    (hB0 : 0 ≤ B₁) (hB1 : B₁ ≤ 4 * D.R.f * D.host.rdE) (hC : 55 * max 1 (1 / Cl) ≤ C ^ 2)
    (hH : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT) : UnitaryVolumeMass.Mass2At D large₂ C := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«plane_mass_bound_of_facts» := P2M_Formalism_MainNotions_BridgeLemma__plane_mass_bound_of_facts_65395416a40b
