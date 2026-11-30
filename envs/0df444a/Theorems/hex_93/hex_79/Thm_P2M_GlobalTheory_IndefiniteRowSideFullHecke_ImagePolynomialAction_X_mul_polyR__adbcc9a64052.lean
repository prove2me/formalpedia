-- Prove2me | Theorems.hex_93.hex_79.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_ImagePolynomialAction_X_mul_polyR__adbcc9a64052
-- name    : P2M_GlobalTheory_IndefiniteRowSideFullHecke_ImagePolynomialAction_X_mul_polyR__adbcc9a64052
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:03:11.46579+00:00
-- url     : https://prove2.me/theorems/937947c3-ea9b-5dd2-9885-a9bbd4467d66
-- title:
--   P2 M Global Theory Indefinite Row Side Full Hecke Image Polynomial Action X mul poly R  adbcc9a64052: P2 M Global Theory Indefinite Row Side Full Hecke Image Polynomial Action X mul poly R  adbcc9a640
-- statement:
--   The P2 M Global Theory Indefinite Row Side Full Hecke Image Polynomial Action X mul poly R  adbcc9a64052 construction uses the P2 M Global Theory Indefinite Row Side Full Hecke Image Polynomial Action X mul poly R  adbcc9a64052 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/ImagePolynomialAction.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/ImagePolynomialAction.lean#L17-L20

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction
open PowerSeries GlobalTheory.BK

theorem P2M_GlobalTheory_IndefiniteRowSideFullHecke_ImagePolynomialAction_X_mul_polyR__adbcc9a64052 (l e : ℕ) (U : Finset ℤ) (η : ℕ) :
    Polynomial.X * polyR₁ l e U η = polyR l e U η - Polynomial.C ((polyR l e U η).eval 0) := by sorry

alias «GlobalTheory».«IndefiniteRowSideFullHecke».«ImagePolynomialAction».«X_mul_polyR₁» := P2M_GlobalTheory_IndefiniteRowSideFullHecke_ImagePolynomialAction_X_mul_polyR__adbcc9a64052
