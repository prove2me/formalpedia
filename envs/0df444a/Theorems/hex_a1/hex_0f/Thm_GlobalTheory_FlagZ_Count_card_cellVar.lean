-- Prove2me | Theorems.hex_a1.hex_0f.Thm_GlobalTheory_FlagZ_Count_card_cellVar
-- name    : GlobalTheory.FlagZ.Count.card_cellVar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:09:29.152487+00:00
-- url     : https://prove2.me/theorems/a10f751f-ddee-5add-9a2e-07e4a54c0e4a
-- title:
--   Count: card cell Var
-- statement:
--   The Count construction uses the card cell Var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellVarietyDimensionCounts.lean#L42-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellVarietyDimensionCounts.lean#L42-L78

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_3e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellVarietyDimensionCounts
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Count

theorem GlobalTheory.FlagZ.Count.card_cellVar (ι : Type) [Fintype ι] (N : ℕ) :
    Nat.card (CellVar (Prod.fst : ι × Fin (N + 1) → ι) Prod.snd) = dimFl ι N ∧
    (∀ j : Fin (N + 1), Nat.card (CellVar (id : ι → ι) (fun _ => j)) = dimGr ι N j) ∧
    ∀ x : ι × Fin (N + 1), 0 < (x.2 : ℕ) → (x.2 : ℕ) < N →
      Nat.card (CellVar (fun y : {y // y ≠ x} => y.1.1) (fun y => y.1.2)) + 1 = dimFl ι N := by sorry
