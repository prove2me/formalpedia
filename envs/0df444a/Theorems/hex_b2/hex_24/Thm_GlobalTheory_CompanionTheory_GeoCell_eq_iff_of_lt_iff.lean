-- Prove2me | Theorems.hex_b2.hex_24.Thm_GlobalTheory_CompanionTheory_GeoCell_eq_iff_of_lt_iff
-- name    : GlobalTheory.CompanionTheory.GeoCell.eq_iff_of_lt_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:26:44.266321+00:00
-- url     : https://prove2.me/theorems/b22431ba-3068-5a1b-8b7f-7137d7591646
-- title:
--   Geo Cell: eq iff of lt iff
-- statement:
--   The Geo Cell construction uses the eq iff of lt iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DoubleCosetBlockMatrix.lean#L14-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DoubleCosetBlockMatrix.lean#L14-L34

import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_7d.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleCosetBlockMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoCell
open GroundTheory.Automorphic.Parabolic

theorem GlobalTheory.CompanionTheory.GeoCell.eq_iff_of_lt_iff {C A B : Type} [LinearOrder A] [LinearOrder B] (f : C → A) (g : C → B)
    (h : ∀ x y, f x < f y ↔ g x < g y) (x y : C) : f x = f y ↔ g x = g y := by sorry
