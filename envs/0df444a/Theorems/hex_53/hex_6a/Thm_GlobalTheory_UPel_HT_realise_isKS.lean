-- Prove2me | Theorems.hex_53.hex_6a.Thm_GlobalTheory_UPel_HT_realise_isKS
-- name    : GlobalTheory.UPel.HT.realise_isKS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T03:16:46.464617+00:00
-- url     : https://prove2.me/theorems/536a4d7a-21ef-531c-a500-9823ed360019
-- title:
--   HT: realise is KS
-- statement:
--   The HT construction uses the realise is KS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorRealiseKodairaSpencerDirection.lean#L107-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorRealiseKodairaSpencerDirection.lean#L107-L115

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_37.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBCTrivSqZeroExt
import Definitions.hex_89.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoords
import Definitions.hex_af.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberGraphFiltrationExistsIsComplStatement
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHodgeFiltrationIffDualNumberGraphReductionStatement
import Definitions.hex_61.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberGraphFiltrationPushforwardMemStatement
import Definitions.hex_2c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberGraphFiltrationIsotropicOfSkewStatement
import Definitions.hex_d4.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieConditionHodgeSubspaceLeHodgeFiltrationStatement
import Definitions.hex_23.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberGraphFiltrationLieOfMapIntoHodgeStatement
import Definitions.hex_76.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsLiftOrderActionHodgeSummand
import Definitions.hex_4d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsPolarisationBundleLiftStatement
import Definitions.hex_dc.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLiftLieOfHodgeSummandLieStatement
import Definitions.hex_1c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieMultiplicitySquareZeroLift
import Definitions.hex_75.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPrimeToPLevelLiftSquareZeroStatement
import Definitions.hex_c9.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorRealiseKodairaSpencerDirection
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
noncomputable section

theorem GlobalTheory.UPel.HT.realise_isKS : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R] (b : GlobalTheory.UPel.HT.Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → ∀ (k : Type) [Field k] [IsAlgClosed k] (t : Sp k ⟶ Sp R) (o₀ : GlobalTheory.UPel.HT.Obj b N t) (β : R →+* k), t = spMap β → ∀ φ : LinearMap.BilinForm k (HdR o₀.A), GlobalTheory.AbDual.IsCorrForm (dp0 k) (𝟙 _) o₀.A o₀.A o₀.P φ → ∀ f : HdR o₀.A →ₗ[k] HdR o₀.A, IsKS (GlobalTheory.HTCount.crysAct o₀) φ (Fil o₀.A) (GlobalTheory.HTCount.lieZ o₀ β) f → ∃ (o' : GlobalTheory.UPel.HT.Obj b N (spMap (algebraMap k (DualNumber k)) ≫ t)) (m' : GlobalTheory.UPel.HT.ObjMap o₀ o' (spMap (TrivSqZeroExt.fstHom k k k).toRingHom)), ∀ x ∈ Fil o₀.A, IsFilLift m'.cart x (f x) := by sorry
