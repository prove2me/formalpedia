-- Prove2me | Theorems.hex_bd.hex_db.Thm_GlobalTheory_TsenCount_coeffHom_map
-- name    : GlobalTheory.TsenCount.coeffHom_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:39:59.638621+00:00
-- url     : https://prove2.me/theorems/bddb2071-7569-4ae3-9c3e-5d9f47ada16f
-- title:
--   Tsen Count: coeff Hom map
-- statement:
--   The Tsen Count construction uses the coeff Hom map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroZeroFormPolynomialIsAlgClosed.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroZeroFormPolynomialIsAlgClosed.lean#L20-L23

import Mathlib
import Definitions.hex_36.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroCommonZeroOfIsHomogeneousStatement
import Definitions.hex_8e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroZeroFormPolynomialIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open GlobalTheory.TsenCount
open Polynomial
variable {σ k : Type} [CommRing k]

theorem GlobalTheory.TsenCount.coeffHom_map (g : k[X]) :
    CoeffHom 0 (g.map (MvPolynomial.C : k →+* MvPolynomial σ k)) := by sorry
