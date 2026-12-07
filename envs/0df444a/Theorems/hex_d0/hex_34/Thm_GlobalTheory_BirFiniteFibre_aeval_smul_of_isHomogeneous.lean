-- Prove2me | Theorems.hex_d0.hex_34.Thm_GlobalTheory_BirFiniteFibre_aeval_smul_of_isHomogeneous
-- name    : GlobalTheory.BirFiniteFibre.aeval_smul_of_isHomogeneous
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T18:59:19.0914+00:00
-- url     : https://prove2.me/theorems/d0346234-b1a1-51e8-8ce0-be86afef79bd
-- title:
--   Bir Finite Fibre: aeval smul of is Homogeneous
-- statement:
--   The Bir Finite Fibre construction uses the aeval smul of is Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormFiniteFibresBirationalLinearSystem.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormFiniteFibresBirationalLinearSystem.lean#L18-L25

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_22.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfRingKrullDimConeIdeal
import Definitions.hex_9e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousFormsQuotientBirationalSystemStatement
import Definitions.hex_ce.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormFiniteFibresBirationalLinearSystem
import Theorems.hex_78.hex_a8.Thm_GlobalTheory_ChowHt_aeval_smul_of_isHomogeneous
import Theorems.hex_bd.hex_57.Thm_GlobalTheory_Chow_aeval_smul_of_isHomogeneous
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
noncomputable section
open GlobalTheory GlobalTheory.BirFiniteFibre
open GlobalTheory.Points

theorem GlobalTheory.BirFiniteFibre.aeval_smul_of_isHomogeneous {F K σ : Type} [CommRing F] [CommRing K] [Algebra F K] {d : ℕ}
    {p : MvPolynomial σ F} (hp : p.IsHomogeneous d) (c : K) (y : σ → K) :
    aeval (c • y) p = c ^ d * aeval y p := by sorry
