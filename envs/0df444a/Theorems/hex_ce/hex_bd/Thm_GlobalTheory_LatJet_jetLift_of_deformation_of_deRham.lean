-- Prove2me | Theorems.hex_ce.hex_bd.Thm_GlobalTheory_LatJet_jetLift_of_deformation_of_deRham
-- name    : GlobalTheory.LatJet.jetLift_of_deformation_of_deRham
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:42:21.669676+00:00
-- url     : https://prove2.me/theorems/cebd6616-092d-5822-b6b7-8e628855718b
-- title:
--   Lat Jet: jet Lift of deformation of de Rham
-- statement:
--   The Lat Jet construction uses the jet Lift of deformation of de Rham property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetLiftOfDeformationDeRham.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetLiftOfDeformationDeRham.lean#L32-L39

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_a7.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetGroupMorphismBaseChangeStatement
import Definitions.hex_ca.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMorphismAdmissibleConnectionStatement
import Definitions.hex_19.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMorphismDeterminantGeneratorStatement
import Definitions.hex_5a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetLiftOfDeformationDeRham
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.LatVal GlobalTheory.LatJet
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatJet

theorem GlobalTheory.LatJet.jetLift_of_deformation_of_deRham (hGD : GlobalTheory.Published.GrothendieckDeformation) (hDR : GlobalTheory.Published.AbelianDeRham)
    (hDC : GlobalTheory.Published.AbelianDualCrystal) : JetLift := by sorry
