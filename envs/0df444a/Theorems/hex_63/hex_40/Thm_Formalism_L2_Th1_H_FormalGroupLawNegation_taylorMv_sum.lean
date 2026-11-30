-- Prove2me | Theorems.hex_63.hex_40.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_taylorMv_sum
-- name    : Formalism.L2.Th1.H.FormalGroupLawNegation.taylorMv_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:41:37.39228+00:00
-- url     : https://prove2.me/theorems/6340cff1-12ce-4f9e-b898-4ba9396accc2
-- title:
--   Formal Group Law Negation: taylor Mv sum
-- statement:
--   The Formal Group Law Negation construction uses the taylor Mv sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/NormLtOne.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/NormLtOne.lean#L43-L57

import Definitions.hex_16.hex_8b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactVersion
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_af.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SubstSingleVar
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_0e.hex_1d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_NormLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (at1)
open Formalism.L2.Th1.E (tensor4 matCoord thetaProd)
open Formalism.L2.Th1.H.FormalGroupLawNegation
variable {n : Type} [Fintype n]

theorem Formalism.L2.Th1.H.FormalGroupLawNegation.taylorMv_sum [DecidableEq n] (hLin : TaylorMvLinear) {κ : Type} (S : Finset κ) (c : κ → ℂ)
    (F : κ → (n → ℂ) → ℂ) (hF : ∀ x, AnalyticAt ℂ (F x) 0) :
    AnalyticAt ℂ (fun z => ∑ x ∈ S, c x * F x z) 0 ∧
      taylorMv (fun z => ∑ x ∈ S, c x * F x z) = ∑ x ∈ S, MvPowerSeries.C (c x) * taylorMv (F x) := by sorry
