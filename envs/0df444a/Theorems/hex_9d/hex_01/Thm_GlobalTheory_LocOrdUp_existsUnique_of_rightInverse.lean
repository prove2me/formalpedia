-- Prove2me | Theorems.hex_9d.hex_01.Thm_GlobalTheory_LocOrdUp_existsUnique_of_rightInverse
-- name    : GlobalTheory.LocOrdUp.existsUnique_of_rightInverse
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:56.672202+00:00
-- url     : https://prove2.me/theorems/9d016b74-cfcd-5c99-9cc6-bad02f6eceb8
-- title:
--   Loc Ord Up: exists Unique of right Inverse
-- statement:
--   The Loc Ord Up construction uses the exists Unique of right Inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonarchimedeanNormBaseChange.lean#L54-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonarchimedeanNormBaseChange.lean#L54-L64

import Mathlib
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Definitions.hex_b2.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationIndexValuationCompatStatement
import Definitions.hex_31.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonarchimedeanNormBaseChange
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Matrix
open GlobalTheory GlobalTheory.LocOrdUp

theorem GlobalTheory.LocOrdUp.existsUnique_of_rightInverse {W L : Type} [CommRing W] [CommRing L] (φ : W →+* L) (hφ : Function.Injective φ)
    {m n : ℕ} {U : Matrix (Fin m) (Fin n) W} {R : Matrix (Fin n) (Fin m) W} (h : U * R = 1)
    (a : Fin n → W) (c : Fin m → L) (hc : c ᵥ* U.map φ = fun j => φ (a j)) : ∃! b, b ᵥ* U = a := by sorry
