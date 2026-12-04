-- Prove2me | Theorems.hex_aa.hex_31.Thm_GlobalTheory_EigBasisExtend_eig_rows_map
-- name    : GlobalTheory.EigBasisExtend.eig_rows_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:38:15.397117+00:00
-- url     : https://prove2.me/theorems/aa31f388-639a-534e-91c5-1c0dee5b0f4a
-- title:
--   Eig Basis Extend: eig rows map
-- statement:
--   The Eig Basis Extend construction uses the eig rows map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenbasisBaseChange.lean#L15-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenbasisBaseChange.lean#L15-L43

import Mathlib
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Definitions.hex_20.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbasisBaseChange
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
open GlobalTheory GlobalTheory.EigBasisExtend

theorem GlobalTheory.EigBasisExtend.eig_rows_map {k K O : Type} [Field k] [Field K] (i : k →+* K) {m n : ℕ} {P : Matrix (Fin m) (Fin n) k}
    (hP : ∀ c, c ᵥ* P = 0 → c = 0) (A : O → Matrix (Fin n) (Fin n) k) (χ : O → k)
    (h : ∀ c, (∀ a, c ᵥ* A a = χ a • c) → ∃ d, d ᵥ* P = c) (c : Fin n → K)
    (hc : ∀ a, c ᵥ* (A a).map i = i (χ a) • c) : ∃ d, d ᵥ* P.map i = c := by sorry
