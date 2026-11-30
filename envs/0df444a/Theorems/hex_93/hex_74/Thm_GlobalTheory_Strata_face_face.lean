-- Prove2me | Theorems.hex_93.hex_74.Thm_GlobalTheory_Strata_face_face
-- name    : GlobalTheory.Strata.face_face
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:19:31.411049+00:00
-- url     : https://prove2.me/theorems/9374a682-655a-40ea-9f09-00401414a7f1
-- title:
--   Strata: face face
-- statement:
--   The Strata construction uses the face face property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ReductionUniformizerPoint.lean#L97-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ReductionUniformizerPoint.lean#L97-L103

import Mathlib
import Definitions.hex_44.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReductionUniformizerPoint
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
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Strata
variable {X : Scheme.{0}} {ι : Type} (I : ι → X.IdealSheafData)
variable [LinearOrder ι]

theorem GlobalTheory.Strata.face_face {s : ℕ} (S : Idx ι (s + 2)) {i j : Fin (s + 2)} (hij : i ≤ j) :
    (face (face S j.succ) i).1 = (face (face S i.castSucc) j).1 := by sorry
