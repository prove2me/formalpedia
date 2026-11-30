-- Prove2me | Theorems.hex_b1.hex_ad.Thm_GroundTheory_Automorphic_FourierWhittaker_summable_pi_prod
-- name    : GroundTheory.Automorphic.FourierWhittaker.summable_pi_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:08:13.010714+00:00
-- url     : https://prove2.me/theorems/b1ad9461-97f3-513c-968d-7968c15c5216
-- title:
--   Fourier Whittaker: summable pi prod
-- statement:
--   The Fourier Whittaker construction uses the summable pi prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L133-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/AdelicCharPairTorusPtSingle.lean#L133-L149

import Mathlib
import Definitions.hex_aa.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AlgebraMapIntegerMemIntegralFiniteAdeles
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain
  Module
open scoped NumberField.AdeleRing FourierTransform Real
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.FourierWhittaker.summable_pi_prod {P : Type*} [Fintype P] {g : ℤ → ℝ} (hg : Summable g) (hg0 : 0 ≤ g) :
    Summable fun n : P → ℤ => ∏ p, g (n p) := by sorry
