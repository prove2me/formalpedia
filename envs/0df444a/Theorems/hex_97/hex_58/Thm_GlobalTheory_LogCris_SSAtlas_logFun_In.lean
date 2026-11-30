-- Prove2me | Theorems.hex_97.hex_58.Thm_GlobalTheory_LogCris_SSAtlas_logFun_In
-- name    : GlobalTheory.LogCris.SSAtlas.logFun_In
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:57:01.052305+00:00
-- url     : https://prove2.me/theorems/9758aa1b-aa83-5fdd-8bc2-7cb4dc4494b3
-- title:
--   SSAtlas: log Fun In
-- statement:
--   The SSAtlas construction uses the log Fun In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsStrictlySemistable.lean#L212-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsStrictlySemistable.lean#L212-L213

import Mathlib
import Definitions.hex_71.hex_76.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSSFun
import Definitions.hex_a7.hex_14.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableModel
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.LogCris
variable {O : Type} [CommRing O]
open GlobalTheory.LogCris.SSAtlas
variable {ϖ : O} {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {ι A : Type} [Fintype ι]
  {k : Type} [CommRing k] (κ : O →+* k)

theorem GlobalTheory.LogCris.SSAtlas.logFun_In (C : SSAtlas ϖ X q ι A) (α : A) {B : CommRingCat.{0}} (y : (C.logFun κ).Pt.obj B) :
    (C.logFun κ).In α y ↔ ⊤ ≤ (show PtOver X q κ B from y).1.2 ⁻¹ᵁ C.U α := by sorry
