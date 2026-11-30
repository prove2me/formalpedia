-- Prove2me | Theorems.hex_b0.hex_8a.Thm_P2M_GlobalTheory_Et_H0_addEquiv__pull_f6c129293f46
-- name    : P2M_GlobalTheory_Et_H0_addEquiv__pull_f6c129293f46
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:48.385657+00:00
-- url     : https://prove2.me/theorems/b08a7827-6b39-5684-bd33-745a3a6dd914
-- title:
--   P2 M Global Theory Et H0 add Equiv  pull f6c129293f46: P2 M Global Theory Et H0 add Equiv  pull f6c129293f46
-- statement:
--   The P2 M Global Theory Et H0 add Equiv  pull f6c129293f46 construction uses the P2 M Global Theory Et H0 add Equiv  pull f6c129293f46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/YonedaAddNaturalityLeft.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/YonedaAddNaturalityLeft.lean#L63-L69

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_bc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_YonedaAddNaturalityLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.Et
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.H0
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

theorem P2M_GlobalTheory_Et_H0_addEquiv__pull_f6c129293f46 {X Y : Scheme.{0}} (f : X ⟶ Y) (x : H R 0 Y) :
    Abelian.Ext.addEquiv₀ (X := (freeOn R).obj X) (Y := coef R) (pull R 0 f x) =
      (freeOn R).map f ≫ Abelian.Ext.addEquiv₀ (X := (freeOn R).obj Y) (Y := coef R) x := by sorry

alias «GlobalTheory».«Et».«H0».«addEquiv₀_pull» := P2M_GlobalTheory_Et_H0_addEquiv__pull_f6c129293f46
