-- Prove2me | Theorems.hex_67.hex_6f.Thm_GlobalTheory_LBDescent_exists_fg_lb
-- name    : GlobalTheory.LBDescent.exists_fg_lb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:30:55.018867+00:00
-- url     : https://prove2.me/theorems/676f3a34-c8d3-4eb9-bae2-557cfc745eae
-- title:
--   LBDescent: exists fg lb
-- statement:
--   The LBDescent construction uses the exists fg lb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsLineBundleDescentToSubfield.lean#L195-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsLineBundleDescentToSubfield.lean#L195-L227

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_61.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleDescentToSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.LBDescent

theorem GlobalTheory.LBDescent.exists_fg_lb {k : Type} [Field k] {C : Type} [CommRing C] [Algebra k C] {B X : Scheme.{0}}
    (pB : B ⟶ Sp k) [QuasiCompact pB] [QuasiSeparated pB] (p : X ⟶ Sp C) (φ : X ⟶ B)
    (hX : IsPullback φ p pB (spMap (algebraMap k C))) (L : LB X) (hL : L.IsLB) :
    ∃ (R : Subalgebra k C) (M : LB (pullback pB (spMap (algebraMap k R))))
      (ρ : X ⟶ pullback pB (spMap (algebraMap k R))), R.FG ∧ M.IsLB ∧ ρ ≫ pullback.fst _ _ = φ ∧
      ρ ≫ pullback.snd _ _ = p ≫ spMap R.val.toRingHom ∧ LBIso L (M.pull ρ) := by sorry
