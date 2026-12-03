-- Prove2me | Theorems.hex_70.hex_e2.Thm_Formalism_MainNotions_N_K_rho_cont
-- name    : Formalism.MainNotions.N.K.rho_cont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:36:11.795646+00:00
-- url     : https://prove2.me/theorems/70e2b125-1298-5812-b0ef-e33cb935175b
-- title:
--   K: rho cont
-- statement:
--   The K construction uses the rho cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L472-L474
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L472-L474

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
variable {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.N.K.rho_cont (hO : PadicCoeff ℓ O) (hA : IsFGTop O A) (ρ : A →ₐ[O] Matrix n n O) : Continuous ρ := by sorry
