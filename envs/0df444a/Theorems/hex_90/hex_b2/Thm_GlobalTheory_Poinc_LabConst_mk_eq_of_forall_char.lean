-- Prove2me | Theorems.hex_90.hex_b2.Thm_GlobalTheory_Poinc_LabConst_mk_eq_of_forall_char
-- name    : GlobalTheory.Poinc.LabConst.mk_eq_of_forall_char
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:52:57.272394+00:00
-- url     : https://prove2.me/theorems/90b214b0-c669-56b9-b1c0-eec833d87162
-- title:
--   Lab Const: mk eq of forall char
-- statement:
--   The Lab Const construction uses the mk eq of forall char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionLabelsConstantCompletedLocalRingClosedPoi.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionLabelsConstantCompletedLocalRingClosedPoi.lean#L18-L35

import Mathlib
import Definitions.hex_6a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteLocalBaseAtClosedPointGroupImports
import Definitions.hex_44.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelEqWeilPairingToricTorsionPointStatement
import Definitions.hex_80.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsToricTorsionLabelClosedPointStatement
import Definitions.hex_67.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLabelsConstantCompletedLocalRingClosedPoi
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.LabConst

theorem GlobalTheory.Poinc.LabConst.mk_eq_of_forall_char {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (k : ℕ) (β₁ β₂ : X)
    (h : ∀ lam : X →+ ZMod k, lam β₁ = lam β₂) :
    (QuotientAddGroup.mk β₁ : X ⧸ (nsmulAddMonoidHom k : X →+ X).range) = QuotientAddGroup.mk β₂ := by sorry
