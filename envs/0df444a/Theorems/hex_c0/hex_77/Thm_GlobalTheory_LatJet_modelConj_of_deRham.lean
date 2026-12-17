-- Prove2me | Theorems.hex_c0.hex_77.Thm_GlobalTheory_LatJet_modelConj_of_deRham
-- name    : GlobalTheory.LatJet.modelConj_of_deRham
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:40:50.608419+00:00
-- url     : https://prove2.me/theorems/c077f9b0-7d27-53b9-a09a-9e0465aa3769
-- title:
--   Lat Jet: model Conj of de Rham
-- statement:
--   The Lat Jet construction uses the model Conj of de Rham property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateModelOfDeRham.lean#L22-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateModelOfDeRham.lean#L22-L58

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTransportEllipticStatement
import Definitions.hex_ee.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointGaloisConjugateStatement
import Definitions.hex_ba.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateModelOfDeRham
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
  IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatJet

theorem GlobalTheory.LatJet.modelConj_of_deRham : GlobalTheory.Published.PeriodComparison → GlobalTheory.Published.AbelianDeRham → GlobalTheory.Published.AbelianDualCrystal → ModelConj := by sorry
