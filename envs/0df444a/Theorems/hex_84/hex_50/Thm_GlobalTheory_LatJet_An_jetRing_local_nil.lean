-- Prove2me | Theorems.hex_84.hex_50.Thm_GlobalTheory_LatJet_An_jetRing_local_nil
-- name    : GlobalTheory.LatJet.An.jetRing_local_nil
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:56:31.722473+00:00
-- url     : https://prove2.me/theorems/8450778a-ea82-5bcf-8a06-7c884ebf69e8
-- title:
--   An: jet Ring local nil
-- statement:
--   The An construction uses the jet Ring local nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartOfHilbertBlumenthal.lean#L25-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartOfHilbertBlumenthal.lean#L25-L54

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_25.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLevelStructureComplexStatement
import Definitions.hex_d0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructureLiftNilpotentStatement
import Definitions.hex_c4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothLocalFactorizationStatement
import Definitions.hex_e8.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothDetGeneratedCoverStatement
import Definitions.hex_12.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartOfHilbertBlumenthal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.An

theorem GlobalTheory.LatJet.An.jetRing_local_nil : ∀ (I : Type) [Fintype I] (n : ℕ) (J : JetRing ℂ I n),
    IsLocalRing J.B ∧ (∀ a : ℂ, J.π (algebraMap ℂ J.B a) = a) ∧ ∀ x ∈ RingHom.ker J.π, IsNilpotent x := by sorry
