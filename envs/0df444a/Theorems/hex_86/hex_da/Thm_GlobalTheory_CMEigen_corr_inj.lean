-- Prove2me | Theorems.hex_86.hex_da.Thm_GlobalTheory_CMEigen_corr_inj
-- name    : GlobalTheory.CMEigen.corr_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:48:47.853405+00:00
-- url     : https://prove2.me/theorems/86dac4f7-3422-5d00-80bb-08a1aa5c42cd
-- title:
--   CMEigen: corr inj
-- statement:
--   The CMEigen construction uses the corr inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeDifferentialsAlgebraic.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeDifferentialsAlgebraic.lean#L50-L54

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeOrdVpBaseChangeOfNeBot
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_bf.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationFormExistsFreeDeRhamStatement
import Definitions.hex_e0.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationFormRingActionSymmetricStatement
import Definitions.hex_99.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeSeparatesEmbeddingsAltBis
import Definitions.hex_34.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodsAlgebraicNonzeroStatement
import Definitions.hex_ee.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodTranscendenceRelationStatement
import Definitions.hex_d4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeDifferentialsAlgebraic
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open GlobalTheory.LatVal GlobalTheory.LatJet
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CMEigen

theorem GlobalTheory.CMEigen.corr_inj {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} (hσ : Function.Injective σ)
    {A : Over (Sp R)} [GrpObj A] {A' : Over (Sp R')} [GrpObj A'] {b : Sp R' ⟶ Sp R} {q : A'.left ⟶ A.left}
    {m : GrpMor (dp0 R) (𝟙 _) A (dp0 R') (𝟙 _) A' σ b q} {x y : HdR A} {x' : HdR A'}
    (hx : m.Corr x x') (hy : m.Corr y x') : x = y := by sorry
