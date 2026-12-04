-- Prove2me | Theorems.hex_5f.hex_f1.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_prod_c
-- name    : Formalism.FourierDecayAlt.P.GermRateSplit.prod_c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:19:24.090838+00:00
-- url     : https://prove2.me/theorems/5ff1a7f8-7e7d-5587-acf7-91c90280214d
-- title:
--   Germ Rate Split: prod c
-- statement:
--   The Germ Rate Split construction uses the prod c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightProductGermIndep.lean#L93-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeightProductGermIndep.lean#L93-L100

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_29.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightProductGermIndep
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRateSplit
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.GermRateSplit.prod_c (κ : ℝ) (hκ : κ ≠ 0) : ∀ n : ℕ,
    ∏ x ∈ Finset.Ico 1 ((n : ℤ) + 1), (κ ^ (1 - 2 * x) / Real.pi) = κ ^ (-((n : ℤ) ^ 2)) / Real.pi ^ n
  := by sorry
