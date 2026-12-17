-- Prove2me | Theorems.hex_cc.hex_c5.Thm_GlobalTheory_T_dual_gram_hermitian_frame
-- name    : GlobalTheory.T.dual_gram_hermitian_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:57:58.300724+00:00
-- url     : https://prove2.me/theorems/ccc5c0f1-a8b6-59b1-9d8f-0f1d6726d429
-- title:
--   T: dual gram hermitian frame
-- statement:
--   The T construction uses the dual gram hermitian frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualGramHermitianFrameStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualGramHermitianFrameStatement.lean#L14-L15

import Mathlib
import Definitions.hex_90.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualGramHermitianFrame
import Definitions.hex_37.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoUniformlyOfFamAt
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_4d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualGramHermitianFrameStatement
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec GlobalTheory.MetFam GlobalTheory.ShFam GlobalTheory.Toroidal GlobalTheory.CxPts
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dual_gram_hermitian_frame : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) (g : ℕ) (Hm : Matrix (Fin g) (Fin g) ℂ), Hm.PosDef → ∑ i, m i = g → ∀ (z : ∀ i, Fin (m i) → Fin g → ℂ) (G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ), (∀ i, (G i).PosDef) → (∀ i b b', G i b b' = (Real.pi : ℂ) * hermForm Hm (z i b') (z i b)) → (∀ i i' b b', i ≠ i' → hermForm Hm (z i b) (z i' b') = 0) → ∀ c c' : Fin g → ℂ, HermFrame.form (HermFrame.dualGram ((Real.pi : ℂ) • Hm)) c c' = ∑ i, HermFrame.form (G i)⁻¹ (fun b => ∑ a, z i b a * c a) (fun b => ∑ a, z i b a * c' a) := by sorry
