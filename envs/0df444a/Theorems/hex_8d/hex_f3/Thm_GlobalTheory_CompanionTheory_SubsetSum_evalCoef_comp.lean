-- Prove2me | Theorems.hex_8d.hex_f3.Thm_GlobalTheory_CompanionTheory_SubsetSum_evalCoef_comp
-- name    : GlobalTheory.CompanionTheory.SubsetSum.evalCoef_comp
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:24:28.164817+00:00
-- url     : https://prove2.me/theorems/8df3b4b5-8f78-4fe0-8b11-75920c9e5fad
-- title:
--   Subset Sum: eval Coef comp
-- statement:
--   The Subset Sum construction uses the eval Coef comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductSubsetSumVanishes.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductSubsetSumVanishes.lean#L29-L33

import Mathlib
import Definitions.hex_d1.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductSubsetSumVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SubsetSum

theorem GlobalTheory.CompanionTheory.SubsetSum.evalCoef_comp {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (P : R[X]) :
    f.comp (evalCoef n P) = evalCoef n (P.map f) := by sorry
