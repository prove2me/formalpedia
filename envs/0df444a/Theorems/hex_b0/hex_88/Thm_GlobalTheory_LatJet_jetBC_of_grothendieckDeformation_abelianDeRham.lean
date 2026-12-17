-- Prove2me | Theorems.hex_b0.hex_88.Thm_GlobalTheory_LatJet_jetBC_of_grothendieckDeformation_abelianDeRham
-- name    : GlobalTheory.LatJet.jetBC_of_grothendieckDeformation_abelianDeRham
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:43:39.1326+00:00
-- url     : https://prove2.me/theorems/b088c2d2-83e2-5259-822c-2ee749ebe613
-- title:
--   Lat Jet: jet BC of grothendieck Deformation abelian De Rham
-- statement:
--   The Lat Jet construction uses the jet BC of grothendieck Deformation abelian De Rham property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetBaseChangeOfDeformation.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetBaseChangeOfDeformation.lean#L54-L59

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_28.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingComplexEmbeddingStatement
import Definitions.hex_fb.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFamilyPullbackFirstStatement
import Definitions.hex_87.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFamilyPullbackSecondStatement
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetBaseChangeOfDeformation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult DividedPowers GlobalTheory.LatJet
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatJet

theorem GlobalTheory.LatJet.jetBC_of_grothendieckDeformation_abelianDeRham : GlobalTheory.Published.GrothendieckDeformation → GlobalTheory.Published.AbelianDeRham → JetBC := by sorry
