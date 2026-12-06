-- Prove2me | Theorems.hex_ab.hex_7f.Thm_GlobalTheory_CurveRootGeometry_EigenSeq_hasSeq_of_hasDieu
-- name    : GlobalTheory.CurveRootGeometry.EigenSeq.hasSeq_of_hasDieu
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:06.041672+00:00
-- url     : https://prove2.me/theorems/ab7f5fd5-ddde-5e90-b8df-003b6c4f5e62
-- title:
--   Eigen Seq: has Seq of has Dieu
-- statement:
--   The Eigen Seq construction uses the has Seq of has Dieu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExtensionOfIso.lean#L81-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExtensionOfIso.lean#L81-L126

import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
import Definitions.hex_34.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExtensionOfIso
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurveRootGeometry GlobalTheory.CurveRootGeometry.EigenSeq

theorem GlobalTheory.CurveRootGeometry.EigenSeq.hasSeq_of_hasDieu : ∀ (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k q] (O : Type) [CommRing O], Splits O k →
  ∀ (c : O →+* O), Function.Involutive c → ∀ (C : Scheme.{0}) [Algebra k Γ(C, ⊤)] [IsIntegral C], IsSmoothProjCurve k C →
  ∀ (G : Over C) [GrpObj G] [IsSemiAbelian G] (i : OAct O G), HasDieu q k c i → HasSeq q k c i := by sorry
