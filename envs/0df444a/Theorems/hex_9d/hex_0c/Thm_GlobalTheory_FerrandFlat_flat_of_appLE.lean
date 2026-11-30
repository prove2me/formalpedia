-- Prove2me | Theorems.hex_9d.hex_0c.Thm_GlobalTheory_FerrandFlat_flat_of_appLE
-- name    : GlobalTheory.FerrandFlat.flat_of_appLE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:12:21.259131+00:00
-- url     : https://prove2.me/theorems/9d0cf1d8-a682-5cd6-8586-c12648981090
-- title:
--   Ferrand Flat: flat of app LE
-- statement:
--   The Ferrand Flat construction uses the flat of app LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFerrandPushoutOverFibreProduct.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFerrandPushoutOverFibreProduct.lean#L10-L11

import Mathlib
import Definitions.hex_5b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackOfForallIsPushoutAppStatement
import Definitions.hex_57.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FerrandPushoutAffineFlatAndPushoutsStatement
import Definitions.hex_6b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFerrandPushoutOverFibreProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
open GlobalTheory GlobalTheory.FerrandFlat

theorem GlobalTheory.FerrandFlat.flat_of_appLE {Y : Scheme.{0}} {P : CommRingCat.{0}} (y : Y ⟶ Spec P) (h : ∀ V : Y.Opens, IsAffineOpen V → (y.appLE ⊤ V (fun _ _ => trivial)).hom.Flat) : Flat y := by sorry
