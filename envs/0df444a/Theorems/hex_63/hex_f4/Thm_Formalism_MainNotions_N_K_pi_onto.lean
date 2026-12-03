-- Prove2me | Theorems.hex_63.hex_f4.Thm_Formalism_MainNotions_N_K_pi_onto
-- name    : Formalism.MainNotions.N.K.pi_onto
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:36:20.640158+00:00
-- url     : https://prove2.me/theorems/63f4c88a-d3b0-5b24-b136-46ba8b85b209
-- title:
--   K: pi onto
-- statement:
--   The K construction uses the pi onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L288-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L288-L303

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {A : Type} [Ring A] [Algebra O A]
  {n : Type} [Fintype n] [DecidableEq n] {T' G : Type} [CommRing T'] [Algebra T' A] [Group G]

theorem Formalism.MainNotions.N.K.pi_onto (ρ : A →ₐ[O] Matrix n n O) (hs : Function.Surjective ρ) (e₁ : A) (v w : n → O)
    (hvw : ∀ i j, ρ e₁ i j = v i * w j) (hwv : ∑ j, w j * v j = 1) : Function.Surjective (piM ρ e₁ w) := by sorry
