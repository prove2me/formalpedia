-- Prove2me | Theorems.hex_80.hex_ac.Thm_GlobalTheory_Desc_GrSpec_cL_psiAt
-- name    : GlobalTheory.Desc.GrSpec.cL_psiAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:58:09.458035+00:00
-- url     : https://prove2.me/theorems/80ac9a97-2f80-511f-a866-0dfae6fe920b
-- title:
--   Gr Spec: c L psi At
-- statement:
--   The Gr Spec construction uses the c L psi At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiAlgebraMap.lean#L190-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiAlgebraMap.lean#L190-L191

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_d1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial HomogeneousLocalization
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Desc GlobalTheory.Desc.GrSpec
variable {R F : Type} [CommRing R] [Field F] {c₀ : R →+* F} {N : ℕ → Set F}
variable (hN : GradedFam c₀ N) (P : Ideal (ring hN)) [P.IsPrime]

theorem GlobalTheory.Desc.GrSpec.cL_psiAt (y : AtPrime (piece hN) P) : cL F (psiAt hN P y) = valL hN P y := by sorry
