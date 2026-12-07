-- Prove2me | Theorems.hex_98.hex_d8.Thm_GlobalTheory_TrueGeo_FinSum_finsum_group
-- name    : GlobalTheory.TrueGeo.FinSum.finsum_group
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T18:50:24.216925+00:00
-- url     : https://prove2.me/theorems/98d8f88d-1c74-5312-9c85-877249ba9e9e
-- title:
--   Fin Sum: finsum group
-- statement:
--   The Fin Sum construction uses the finsum group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalEquationsHeightSum.lean#L18-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalEquationsHeightSum.lean#L18-L40

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_33.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointGeometricFibresFinite
import Definitions.hex_c5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionHeightLowerBound
import Definitions.hex_d6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CartierLocalEquationCommonStatement
import Definitions.hex_df.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArithmeticVarietyDimZeroFiniteStatement
import Definitions.hex_14.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaOrderStatement
import Definitions.hex_31.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEquationsHeightSum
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.FinSum

theorem GlobalTheory.TrueGeo.FinSum.finsum_group {α β : Type} (f : α → ℝ) (hf : (Function.support f).Finite) (R : β → α → Prop)
    (h : ∀ a, f a ≠ 0 → ∃! b, R b a) : ∑ᶠ a, f a = ∑ᶠ b, ∑ᶠ (a) (_ : R b a), f a := by sorry
