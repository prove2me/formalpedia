-- Prove2me | Theorems.hex_c8.hex_87.Thm_Formalism_MainNotions_flipTwoThree_b_opNormAt_comp
-- name    : Formalism.MainNotions.flipTwoThree.b_opNormAt_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:13:51.277258+00:00
-- url     : https://prove2.me/theorems/c8877753-e08a-5b5c-832b-96eca357f306
-- title:
--   flip Two Three: b op Norm At comp
-- statement:
--   The flip Two Three construction uses the b op Norm At comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L472-L491
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L472-L491

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset

theorem Formalism.MainNotions.flipTwoThree.b_opNormAt_comp {K : Type} [Field K] [NumberField K] [StarRing K]
    {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    {W κ : Type} [AddCommGroup W] [Module K W] [Fintype κ] [DecidableEq κ]
    {U μ : Type} [AddCommGroup U] [Module K U] [Fintype μ] [DecidableEq μ]
    (b : Module.Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (b' : Module.Basis κ K W)
    (X' : InfinitePlace K → Matrix κ κ ℂ) (b'' : Module.Basis μ K U) (X'' : InfinitePlace K → Matrix μ μ ℂ)
    (hX' : ∀ v, IsUnit (X' v).det) (v : InfinitePlace K) (φ : V →ₗ[K] W) (ψ : W →ₗ[K] U) :
    Formalism.HN.opNormAt b X b'' X'' v (ψ.comp φ) ≤ Formalism.HN.opNormAt b' X' b'' X'' v ψ * Formalism.HN.opNormAt b X b' X' v φ := by sorry
