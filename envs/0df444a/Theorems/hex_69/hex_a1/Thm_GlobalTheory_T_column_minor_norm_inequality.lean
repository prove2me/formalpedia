-- Prove2me | Theorems.hex_69.hex_a1.Thm_GlobalTheory_T_column_minor_norm_inequality
-- name    : GlobalTheory.T.column_minor_norm_inequality
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:40:47.144716+00:00
-- url     : https://prove2.me/theorems/69a194bd-9d0d-519c-90a2-42b358809d8b
-- title:
--   T: column minor norm inequality
-- statement:
--   The T construction uses the column minor norm inequality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnMinorNormInequalityStatement.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnMinorNormInequalityStatement.lean#L9-L16

import Mathlib
import Definitions.hex_da.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequality
import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_af.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequalityStatement
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.column_minor_norm_inequality : ∀ {K : Type} [Field K] (w : AbsoluteValue K ℝ), IsNonarchimedean w → ∀ {n g : ℕ} (H : Matrix (Fin n) (Fin g) K),
    (0 < colMinor w H Finset.univ ↔ Function.Injective H.mulVec) ∧
    (Function.Injective H.mulVec → (∀ S, 0 < colMinor w H S) ∧ ∀ (S : Finset (Fin g)) (i : Fin g), i ∉ S →
      (∀ u : Fin g → K, u i = 1 → (∀ l, l ∉ S → l ≠ i → u l = 0) →
        colMinor w H (insert i S) ≤ colMinor w H S * supN w (H.mulVec u)) ∧
      ∃ u : Fin g → K, u i = 1 ∧ (∀ l, l ∉ S → l ≠ i → u l = 0) ∧
        colMinor w H (insert i S) = colMinor w H S * supN w (H.mulVec u)) := by sorry
