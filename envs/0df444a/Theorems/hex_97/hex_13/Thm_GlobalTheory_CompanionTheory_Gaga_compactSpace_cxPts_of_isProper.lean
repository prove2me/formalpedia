-- Prove2me | Theorems.hex_97.hex_13.Thm_GlobalTheory_CompanionTheory_Gaga_compactSpace_cxPts_of_isProper
-- name    : GlobalTheory.CompanionTheory.Gaga.compactSpace_cxPts_of_isProper
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T21:21:39.769211+00:00
-- url     : https://prove2.me/theorems/97130bf7-9115-5922-bebd-855d5d77daf8
-- title:
--   Gaga: compact Space cx Pts of is Proper
-- statement:
--   The Gaga construction uses the compact Space cx Pts of is Proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CompactSpaceCxPtsOfIsProper.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/CompactSpaceCxPtsOfIsProper.lean#L12-L14

import Mathlib
import Definitions.hex_29.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SerreHolomorphicSectionsHolds
import Definitions.hex_a9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactSpacePts
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_85.hex_36.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_CompactSpaceComplexPointsOfProper
import Definitions.hex_85.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CompactSpaceCxPtsOfIsProper
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Gaga

theorem GlobalTheory.CompanionTheory.Gaga.compactSpace_cxPts_of_isProper :
    ∀ (Y : Scheme.{0}) (p : Y ⟶ Sp ℂ), IsProper p → CompactSpace (CxPts p (RingHom.id ℂ)) := by sorry
