-- Prove2me | Theorems.hex_72.hex_56.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IntegralMatrixTranslation_leftTr_mk
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.IntegralMatrixTranslation.leftTr_mk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:01:44.914272+00:00
-- url     : https://prove2.me/theorems/72564733-e297-5e94-a080-d14cda1a2487
-- title:
--   Integral Matrix Translation: left Tr mk
-- statement:
--   The Integral Matrix Translation construction uses the left Tr mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/IntegralMatrixTranslation.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/IntegralMatrixTranslation.lean#L95-L97

import Mathlib
import Definitions.hex_c8.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IntegralMatrixTranslation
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IntegralMatrixTranslation
open Polynomial
variable (O : Type) [CommRing O] (F : Type) [Field F] [Algebra O F]
variable (R : Type) [CommRing R]
variable {O F}
variable (O F)

theorem GlobalTheory.IndefiniteRowSideFullHecke.IntegralMatrixTranslation.leftTr_mk (r n : ℕ) (u : Matrix (Fin r) (Fin n) F) (g : GL (Fin r) F) :
    leftTr O F R r n u (QuotientGroup.mk g) =
      phi0 O F R r n (((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) * u) := by sorry
