-- Prove2me | Theorems.hex_c1.hex_bf.Thm_GlobalTheory_HSShort_Supp_exists_finite_lines
-- name    : GlobalTheory.HSShort.Supp.exists_finite_lines
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T19:05:05.927276+00:00
-- url     : https://prove2.me/theorems/c1bf359b-efc1-5f0e-af0e-d0e37452b184
-- title:
--   Supp: exists finite lines
-- statement:
--   The Supp construction uses the exists finite lines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearSectionFiniteInOpenOffBadForm.lean#L41-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearSectionFiniteInOpenOffBadForm.lean#L41-L61

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_ba.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormZeroSetExtensionFieldIffCommonConeZeroStatement
import Definitions.hex_28.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsetOfForallPtMem
import Definitions.hex_fc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqIsoSpecComp
import Definitions.hex_3e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSectionFiniteInOpenOffBadForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice GlobalTheory.HSShort
noncomputable section
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.Supp

theorem GlobalTheory.HSShort.Supp.exists_finite_lines {K : Type} [Field K] [IsAlgClosed K] {N : ℕ} {G : MvPolynomial (Fin 1 × Fin N) K}
    (hG : G ≠ 0) : ∃ R : Set (Fin N → K), R.Finite ∧ ∀ y : Fin N → K, y ≠ 0 →
      (∀ ξ : Fin N → K, ∑ j, ξ j * y j = 0 → eval (fun p => ξ p.2) G = 0) → ∃ r ∈ R, ∃ c : K, y = c • r := by sorry
