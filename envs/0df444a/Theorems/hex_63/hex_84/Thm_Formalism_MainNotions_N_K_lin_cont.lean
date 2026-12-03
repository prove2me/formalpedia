-- Prove2me | Theorems.hex_63.hex_84.Thm_Formalism_MainNotions_N_K_lin_cont
-- name    : Formalism.MainNotions.N.K.lin_cont
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:36:12.608453+00:00
-- url     : https://prove2.me/theorems/6384bee7-56fb-561d-aab7-94b51df1e21f
-- title:
--   K: lin cont
-- statement:
--   The K construction uses the lin cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L452-L458
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L452-L458

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.SF
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff IsFGTop)
variable {ℓ : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
  {A : Type} [Ring A] [Algebra O A] [TopologicalSpace A] [IsTopologicalAddGroup A]

theorem Formalism.MainNotions.N.K.lin_cont (hO : PadicCoeff ℓ O) (hA : IsFGTop O A) {N : Type} [AddCommGroup N] [Module O N] [TopologicalSpace N]
    [ContinuousAdd N] [ContinuousSMul O N] (g : A →ₗ[O] N) : Continuous g := by sorry
