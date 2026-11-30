-- Prove2me | Theorems.hex_aa.hex_53.Thm_Formalism_L2_Th1_H_FormalGroupLawNegation_norm_coeff
-- name    : Formalism.L2.Th1.H.FormalGroupLawNegation.norm_coeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:42:38.350263+00:00
-- url     : https://prove2.me/theorems/aa53f419-470e-411a-ac4e-1b2ba7c19fd8
-- title:
--   Formal Group Law Negation: norm coeff
-- statement:
--   The Formal Group Law Negation construction uses the norm coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/NormLtOne.lean#L63-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/NormLtOne.lean#L63-L94

import Definitions.hex_16.hex_8b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactVersion
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_af.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SubstSingleVar
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_0e.hex_1d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_NormLtOne
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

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

theorem Formalism.L2.Th1.H.FormalGroupLawNegation.norm_coeff {l : ℕ} [Fact l.Prime] (ι : ℂ ≃+* ℂ_[l]) {V : Type} [AddCommGroup V] [Module ℂ V]
    (H : Sesq V) (Λb : AddSubgroup V) (hsd : IsSelfDual H Λb) (β : V → ℂ) (hβ : IsSemiChar H Λb β)
    (n' : ℕ) (hn' : ¬ l ∣ n') (ε : ℂ) (hε : ‖ι ε‖ ≤ 1) (s x : V) (N : ℕ) (hN : 0 < N)
    (hs : (N : ℂ) • s ∈ Λb) (hx : x ∈ Λb) :
    ‖ι (ε * ((Real.sqrt n' : ℝ) : ℂ)⁻¹ * β x
      * Complex.exp (-(Real.pi : ℂ) * Complex.I * (altE H s x : ℂ)))‖ ≤ 1 := by sorry
