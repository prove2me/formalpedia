-- Prove2me | Theorems.hex_59.hex_cd.Thm_CompanionTheory_Groth_prodIrr_append_one
-- name    : CompanionTheory.Groth.prodIrr_append_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:31:39.874569+00:00
-- url     : https://prove2.me/theorems/59cde3cd-7a03-5462-a109-c38bcf7b378f
-- title:
--   Groth: prod Irr append one
-- statement:
--   The Groth construction uses the prod Irr append one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/ClassProductIrreducibleFold.lean#L68-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/ClassProductIrreducibleFold.lean#L68-L78

import Mathlib
import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquivStatement
import Definitions.hex_ec.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivProdIrrZero
import Definitions.hex_03.hex_05.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ClassProductIrreducibleFold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
open CompanionTheory CompanionTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem CompanionTheory.Groth.prodIrr_append_one (hM : MulCls k) {h : ℕ} (x₀ : IrrGL k) (y : Fin h → IrrGL k)
    (hy : ∑ a, (y a).1 = ∑ a, (y a).1) (hfl : HasFiniteLength (prodIrr y hy))
    (happ : ∑ a, (Fin.append (fun _ : Fin 1 => x₀) y a).1 = x₀.1 + ∑ a, (y a).1) :
    HasFiniteLength (prodIrr (Fin.append (fun _ : Fin 1 => x₀) y) happ) ∧
      cl0 (prodIrr (Fin.append (fun _ : Fin 1 => x₀) y) happ) = mulR (sg x₀) (cl0 (prodIrr y hy)) := by sorry
