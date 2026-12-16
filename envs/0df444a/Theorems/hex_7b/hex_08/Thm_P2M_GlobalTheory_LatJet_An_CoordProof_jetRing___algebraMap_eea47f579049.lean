-- Prove2me | Theorems.hex_7b.hex_08.Thm_P2M_GlobalTheory_LatJet_An_CoordProof_jetRing___algebraMap_eea47f579049
-- name    : P2M_GlobalTheory_LatJet_An_CoordProof_jetRing___algebraMap_eea47f579049
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:03:37.248206+00:00
-- url     : https://prove2.me/theorems/7b085bff-01f2-54b7-bedd-c91be6370d62
-- title:
--   P2 M Global Theory Lat Jet An Coord Proof jet Ring   algebra Map eea47f579049: P2 M Global Theory Lat Jet An Coord Proof jet Ring   algebra Map eea47f579049
-- statement:
--   The P2 M Global Theory Lat Jet An Coord Proof jet Ring   algebra Map eea47f579049 construction uses the P2 M Global Theory Lat Jet An Coord Proof jet Ring   algebra Map eea47f579049 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordinateExistenceOfPeriods.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoordinateExistenceOfPeriods.lean#L58-L60

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_62.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfFderivEqZero
import Definitions.hex_3c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolUnifReparam
import Definitions.hex_45.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDeformationMultiplicationStatement
import Definitions.hex_fb.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetOmegaEqConstMulDetStatement
import Definitions.hex_21.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeSeparatesEmbeddingsStatement
import Definitions.hex_87.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordinateExistenceOfPeriods
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.PeriodFamily
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum iterD defCoord polydisc)
open GlobalTheory.LatJet GlobalTheory.LatJet.An
open scoped Classical Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An
open GlobalTheory.LatJet.An.CoordProof

theorem P2M_GlobalTheory_LatJet_An_CoordProof_jetRing___algebraMap_eea47f579049 {I : Type} [Fintype I] {n : ℕ} (J : JetRing ℂ I n) (a : ℂ) : J.π (algebraMap ℂ J.B a) = a := by sorry

alias «GlobalTheory».«LatJet».«An».«CoordProof».«jetRing_π_algebraMap» := P2M_GlobalTheory_LatJet_An_CoordProof_jetRing___algebraMap_eea47f579049
