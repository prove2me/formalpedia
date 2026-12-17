-- Prove2me | Theorems.hex_91.hex_1c.Thm_GlobalTheory_ShFam_GalCarry_Corr_CentreOfDominating_spMap_closedPoint
-- name    : GlobalTheory.ShFam.GalCarry.Corr.CentreOfDominating.spMap_closedPoint
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:50:21.656653+00:00
-- url     : https://prove2.me/theorems/911c6f4d-c46c-50af-83ce-def498211600
-- title:
--   Centre Of Dominating: sp Map closed Point
-- statement:
--   The Centre Of Dominating construction uses the sp Map closed Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SideGenericPointRelation.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SideGenericPointRelation.lean#L16-L25

import Mathlib
import Definitions.hex_53.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Side
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_4b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SideGenericPointRelation
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Corr
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Corr GlobalTheory.ShFam.GalCarry.Corr.CentreOfDominating

theorem GlobalTheory.ShFam.GalCarry.Corr.CentreOfDominating.spMap_closedPoint {W : Type} [CommRing W] [IsLocalRing W] {Ω : Type} [Field Ω] (r : W →+* Ω)
    (hr : RingHom.ker r = IsLocalRing.maximalIdeal W) :
    (spMap r) (IsLocalRing.closedPoint Ω) = IsLocalRing.closedPoint W := by sorry
