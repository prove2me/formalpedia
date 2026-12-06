-- Prove2me | Theorems.hex_76.hex_73.Thm_GlobalTheory_CurveRootGeometry_EigenSeq_isExtension_of_iso
-- name    : GlobalTheory.CurveRootGeometry.EigenSeq.isExtension_of_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:49:29.296056+00:00
-- url     : https://prove2.me/theorems/7673a634-3952-5481-a4b6-4ae99f5387b6
-- title:
--   Eigen Seq: is Extension of iso
-- statement:
--   The Eigen Seq construction uses the is Extension of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExtensionOfIso.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExtensionOfIso.lean#L71-L75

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

theorem GlobalTheory.CurveRootGeometry.EigenSeq.isExtension_of_iso {X : Scheme.{0}} {A A' H B B' : X.Modules} (α : A ≅ A') (β : B' ≅ B)
    {f : A' ⟶ H} {g : H ⟶ B'} {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact) :
    IndefiniteRowSideFullHecke.FrobeniusTwistEigen.IsExtension A H B := by sorry
