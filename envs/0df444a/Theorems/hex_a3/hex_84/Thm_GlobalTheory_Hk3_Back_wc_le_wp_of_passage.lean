-- Prove2me | Theorems.hex_a3.hex_84.Thm_GlobalTheory_Hk3_Back_wc_le_wp_of_passage
-- name    : GlobalTheory.Hk3.Back.wc_le_wp_of_passage
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:47.156828+00:00
-- url     : https://prove2.me/theorems/a38439f8-d5c0-58ef-bd23-799115ff7f63
-- title:
--   Back: wc le wp of passage
-- statement:
--   The Back construction uses the wc le wp of passage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenPartLeTypePartOfPassage.lean#L83-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenPartLeTypePartOfPassage.lean#L83-L125

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_af.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharacterisationPlacesPartsOfWeakStatement
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalOperatorsFormsOnRankSpaceNormalStatement
import Definitions.hex_50.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CarriedPartEigensystemPassageOfTypeStatement
import Definitions.hex_82.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodProjectorUnitaryFormsModelLaws
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBaseLevelVectorInGoodAlgebraicFormsSpanStatement
import Definitions.hex_1b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemISupTypePartsOfGoodBaseFormsStatement
import Definitions.hex_8a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenPartLeTypePartOfPassage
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
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.Back

theorem GlobalTheory.Hk3.Back.wc_le_wp_of_passage : HoweUnram → ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3), GlobalTheory.Chain.LiftInteg D → R.WeakCharacterisation F → R.toRealDat.ExAt → SchurAll R.toRealDat → InertJunk A3 → ∀ s, A3.fam3.Ok3 s → GoodGeneric A3.A.X F.P0 F.ψ0⁻¹ → R.toRealDat.LUnif → R.PGUnit F → R.PGEquiv F → R.PLevW F → R.PThmA → (0 < R.kap ∧ ∀ i t p, 0 < R.lam3 i t p A3.A.v0) → R.PThmB → R.TrISem F A3.trI → (R.toCx3 F).PartsW false → A3.fam3.TypesSep3 → ∀ j pl cV cW, LiftDict R j A3.A.μ0 pl cV cW → ∀ (p : A3.fam3.base3.Ix) c, cxSys D.what₂.embLL ((A3.liftI j A3.A.μ0).HasRes3 (A3.fam3.tr3 j p.1)) (labW j pl cW c) → R.Wc' j c ≤ R.Wp3 j p := by sorry
