-- Prove2me | Theorems.hex_b9.hex_7f.Thm_GlobalTheory_BoundaryForm_exists_form_vanishing
-- name    : GlobalTheory.BoundaryForm.exists_form_vanishing
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T18:59:53.481487+00:00
-- url     : https://prove2.me/theorems/b97f3915-0a71-5cd5-b370-89fa20e4d2f7
-- title:
--   Boundary Form: exists form vanishing
-- statement:
--   The Boundary Form construction uses the exists form vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormOutsideImageIdealVanishingOnBoundary.lean#L28-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormOutsideImageIdealVanishingOnBoundary.lean#L28-L49

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_22.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfRingKrullDimConeIdeal
import Definitions.hex_9e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousFormsQuotientBirationalSystemStatement
import Definitions.hex_34.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormOutsideImageIdealVanishingOnBoundary
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice GlobalTheory.HSShort
set_option autoImplicit false
open GlobalTheory GlobalTheory.BoundaryForm

theorem GlobalTheory.BoundaryForm.exists_form_vanishing : ∀ (F : Type) [Field F] [NumberField F] (T : Tuple F), T.IsGeometric → T.Birational →
    ∃ (d : ℕ) (g : MvPolynomial (Fin T.N) F), g.IsHomogeneous d ∧ g ∉ T.imageIdeal ∧
      ∀ (K : Type) [Field K] [Algebra F K] (x : T.Pt K), ptOf x.1 ∈ T.bd → aeval (T.coords x.1) g = 0 := by sorry
