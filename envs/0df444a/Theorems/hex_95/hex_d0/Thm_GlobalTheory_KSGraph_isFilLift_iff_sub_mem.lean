-- Prove2me | Theorems.hex_95.hex_d0.Thm_GlobalTheory_KSGraph_isFilLift_iff_sub_mem
-- name    : GlobalTheory.KSGraph.isFilLift_iff_sub_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T23:31:11.208487+00:00
-- url     : https://prove2.me/theorems/95d0236e-bfdd-5b7d-a011-5d802a5b744d
-- title:
--   KSGraph: is Fil Lift iff sub mem
-- statement:
--   The KSGraph construction uses the is Fil Lift iff sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFiltrationLiftDeterminesModFil.lean#L31-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFiltrationLiftDeterminesModFil.lean#L31-L52

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_f9.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerUniqueValueAbelianSchemeField
import Definitions.hex_05.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructure
import Definitions.hex_d1.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFiltrationLiftDeterminesModFil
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
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KSGraph

theorem GlobalTheory.KSGraph.isFilLift_iff_sub_mem : ∀ (k : Type) [Field k] (A₀ : Over (Sp k)) [GrpObj A₀] (A' : Over (Sp (DualNumber k))) [GrpObj A'] (i : A₀.left ⟶ A'.left) (h : IsGrpPullback A₀ A' (spMap (TrivSqZeroExt.fstHom k k k).toRingHom) i), IsAbelianScheme A' → ∀ x ∈ Fil A₀, ∀ y y' : HdR A₀, IsFilLift h x y → (IsFilLift h x y' ↔ y' - y ∈ Fil A₀) := by sorry
