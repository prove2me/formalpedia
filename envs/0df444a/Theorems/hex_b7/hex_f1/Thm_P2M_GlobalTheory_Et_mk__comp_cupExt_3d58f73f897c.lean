-- Prove2me | Theorems.hex_b7.hex_f1.Thm_P2M_GlobalTheory_Et_mk__comp_cupExt_3d58f73f897c
-- name    : P2M_GlobalTheory_Et_mk__comp_cupExt_3d58f73f897c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:35:05.153148+00:00
-- url     : https://prove2.me/theorems/b7f170e3-0830-564f-a1a6-b21c8fb4f0ac
-- title:
--   P2 M Global Theory Et mk  comp cup Ext 3d58f73f897c: P2 M Global Theory Et mk  comp cup Ext 3d58f73f897c
-- statement:
--   The P2 M Global Theory Et mk  comp cup Ext 3d58f73f897c construction uses the P2 M Global Theory Et mk  comp cup Ext 3d58f73f897c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PreservesFiniteLimitsTensorLeftSheafify.lean#L294-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PreservesFiniteLimitsTensorLeftSheafify.lean#L294-L311

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableAlt
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_YonedaAddNaturalityLeft
import Definitions.hex_6e.hex_80.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsGrothendieckAbelianPresheaf
import Definitions.hex_fd.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PreservesFiniteLimitsTensorLeftSheafify
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory Enriched.FunctorCategory
open scoped MonoidalClosed
open GlobalTheory GlobalTheory.Et
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
attribute [instance] FlatCoef.preservesFiniteLimits_tensorRight
variable [FlatCoef R]

theorem P2M_GlobalTheory_Et_mk__comp_cupExt_3d58f73f897c {X Y : Scheme.{0}} (f : X ⟶ Y) {i j n : ℕ} (h : i + j = n) (a : HS R (coef R) i Y)
    (b : HS R (coef R) j Y) :
    (Abelian.Ext.mk₀ ((freeOn R).map f)).comp (cupExt R Y h a b) (zero_add n) =
      cupExt R X h ((Abelian.Ext.mk₀ ((freeOn R).map f)).comp a (zero_add i))
        ((Abelian.Ext.mk₀ ((freeOn R).map f)).comp b (zero_add j)) := by sorry

alias «GlobalTheory».«Et».«mk₀_comp_cupExt» := P2M_GlobalTheory_Et_mk__comp_cupExt_3d58f73f897c
