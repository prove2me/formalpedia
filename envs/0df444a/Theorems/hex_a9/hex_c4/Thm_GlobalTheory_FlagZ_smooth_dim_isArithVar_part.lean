-- Prove2me | Theorems.hex_a9.hex_c4.Thm_GlobalTheory_FlagZ_smooth_dim_isArithVar_part
-- name    : GlobalTheory.FlagZ.smooth_dim_isArithVar_part
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:36:28.245907+00:00
-- url     : https://prove2.me/theorems/a9c452b6-815f-5f6b-981b-dbb2cc7e2287
-- title:
--   Flag Z: smooth dim is Arith Var part
-- statement:
--   The Flag Z construction uses the smooth dim is Arith Var part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialFlagSmoothArithmetic.lean#L49-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialFlagSmoothArithmetic.lean#L49-L56

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_1e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersionStatement
import Definitions.hex_56.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointInSomeCellStatement
import Definitions.hex_6d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmetic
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
open GlobalTheory GlobalTheory.FlagZ
variable {ι κ : Type} [Fintype ι] [Finite κ] {N : ℕ} (a : κ → ι) (l : κ → Fin (N + 1))

theorem GlobalTheory.FlagZ.smooth_dim_isArithVar_part : ∀ (ι κ : Type) [Fintype ι] [Finite κ] (N : ℕ) (a : κ → ι) (l : κ → Fin (N + 1)),
    SmoothOfRelativeDimension (Nat.card (CellVar a l)) (str a l) ∧
      topologicalKrullDim (Part a l) = (Nat.card (CellVar a l) + 1 : ℕ) ∧
      GlobalTheory.IsArithVar (str a l) (Nat.card (CellVar a l)) := by sorry
