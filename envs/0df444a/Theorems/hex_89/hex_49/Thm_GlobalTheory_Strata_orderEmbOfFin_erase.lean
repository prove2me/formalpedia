-- Prove2me | Theorems.hex_89.hex_49.Thm_GlobalTheory_Strata_orderEmbOfFin_erase
-- name    : GlobalTheory.Strata.orderEmbOfFin_erase
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:57.642446+00:00
-- url     : https://prove2.me/theorems/89496be5-e482-524a-b5fb-b652c0fc065f
-- title:
--   Strata: order Emb Of Fin erase
-- statement:
--   The Strata construction uses the order Emb Of Fin erase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ReductionUniformizerPoint.lean#L88-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ReductionUniformizerPoint.lean#L88-L95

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

theorem GlobalTheory.Strata.orderEmbOfFin_erase {S : Finset ι} {n : ℕ} (h : S.card = n + 1) (k : Fin (n + 1))
    (h' : (S.erase (S.orderEmbOfFin h k)).card = n) (m : Fin n) :
    (S.erase (S.orderEmbOfFin h k)).orderEmbOfFin h' m = S.orderEmbOfFin h (k.succAbove m) := by sorry
