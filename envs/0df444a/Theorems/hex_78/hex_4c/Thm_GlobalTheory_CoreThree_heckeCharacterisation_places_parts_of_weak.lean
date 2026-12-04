-- Prove2me | Theorems.hex_78.hex_4c.Thm_GlobalTheory_CoreThree_heckeCharacterisation_places_parts_of_weak
-- name    : GlobalTheory.CoreThree.heckeCharacterisation_places_parts_of_weak
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:23:28.54718+00:00
-- url     : https://prove2.me/theorems/784c7b15-c4bf-525d-bdee-f66a0b7c079d
-- title:
--   Core Three: hecke Characterisation places parts of weak
-- statement:
--   The Core Three construction uses the hecke Characterisation places parts of weak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharacterisationPlacesPartsOfWeak.lean#L57-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeCharacterisationPlacesPartsOfWeak.lean#L57-L122

import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreClausesOfWeakCharacterisation
import Definitions.hex_b8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharactersUnramifiedOffLevelPlaces
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_44.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharacterisationPlacesPartsOfWeak
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoreThree

theorem GlobalTheory.CoreThree.heckeCharacterisation_places_parts_of_weak : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3), R.WeakCharacterisation F → (R.toRealDat.ExAt → Core R.toRealDat F.lv2) ∧ IsSF R.toRealDat R.SF ∧ (∀ t, ∀ Q ∈ A3.okI t, Good R.toRealDat t (R.plI Q) ∧ conjPl (R.plI Q) = R.plI Q) ∧ (∀ P, Good R.toRealDat A3.A.μ0 P → (conjPl P = P → ∃ Q ∈ A3.okI A3.A.μ0, R.plI Q = P) ∧ (conjPl P ≠ P → ∃ P0 ∈ A3.A.ok A3.A.μ0, R.pl P0 = P)) ∧ (∀ c, R.EEc c = EEc R.toRealDat R.SF c) ∧ (∀ i c, R.Wc' i c = Wcc R.toRealDat R.SF i c) ∧ (A3.A.ok A3.A.μ0).Nonempty := by sorry
