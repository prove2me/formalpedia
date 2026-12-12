-- Prove2me | Theorems.hex_9d.hex_3c.Thm_GlobalTheory_Desc_GrSpec_psiAt_mk
-- name    : GlobalTheory.Desc.GrSpec.psiAt_mk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T16:52:11.283092+00:00
-- url     : https://prove2.me/theorems/9d3c638e-55ee-5d70-95ff-2961336ce52f
-- title:
--   Gr Spec: psi At mk
-- statement:
--   The Gr Spec construction uses the psi At mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiAlgebraMap.lean#L193-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiAlgebraMap.lean#L193-L195

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_d1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiAlgebraMap
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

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

theorem GlobalTheory.Desc.GrSpec.psiAt_mk (g : NumDenSameDeg (piece hN) P.primeCompl) :
    psiAt hN P (mk g) = ((g.num : ring hN) : F[X]).coeff g.deg / ((g.den : ring hN) : F[X]).coeff g.deg := by sorry
