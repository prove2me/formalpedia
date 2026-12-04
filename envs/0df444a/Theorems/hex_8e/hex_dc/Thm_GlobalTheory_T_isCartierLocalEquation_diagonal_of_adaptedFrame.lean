-- Prove2me | Theorems.hex_8e.hex_dc.Thm_GlobalTheory_T_isCartierLocalEquation_diagonal_of_adaptedFrame
-- name    : GlobalTheory.T.isCartierLocalEquation_diagonal_of_adaptedFrame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:22:24.121498+00:00
-- url     : https://prove2.me/theorems/8edcf2aa-053f-51b6-a5c9-5c7caceb45fe
-- title:
--   T: is Cartier Local Equation diagonal of adapted Frame
-- statement:
--   The T construction uses the is Cartier Local Equation diagonal of adapted Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCartierLocalEquationDiagonalOfAdaptedFrameStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCartierLocalEquationDiagonalOfAdaptedFrameStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e3.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCartierLocalEquationDiagonalOfAdaptedFrame
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_4c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCartierLocalEquationDiagonalOfAdaptedFrameStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCartierLocalEquation_diagonal_of_adaptedFrame : ∀ (F : Type) [Field F] (Y : Var F) (ι : Type) (m : ι → ℕ) (E' : Fr (ratOf Y) m m) (gr : Root m → Y.Dv), ∀ B ∈ E'.S (genericPoint Y.X), (∀ (y : Y.X) (x : Root m), ∃ A ∈ E'.S y, ∃ t : Y.Fnˣ, (B * A⁻¹) x.1 x.2 x.2 = t ∧ (gr x).IsEqn y t) → ∀ (y : Y.X), ∀ A ∈ E'.S y, Par m ⊤ (B * A⁻¹) ∧ ∀ x : Root m, ∃ t : Y.Fnˣ, (B * A⁻¹) x.1 x.2 x.2 = t ∧ (gr x).IsEqn y t := by sorry
