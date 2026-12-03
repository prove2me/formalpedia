-- Prove2me | Theorems.hex_95.hex_cb.Thm_Formalism_MainNotions_N_K_evEM_act
-- name    : Formalism.MainNotions.N.K.evEM_act
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:36:11.906805+00:00
-- url     : https://prove2.me/theorems/95cbddba-348a-5606-becf-06a25ad59c1c
-- title:
--   K: ev EM act
-- statement:
--   The K construction uses the ev EM act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L202-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L202-L205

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
  {m : Type} [Fintype m] [DecidableEq m]

theorem Formalism.MainNotions.N.K.evEM_act (ρ₁ : A →ₐ[O] Matrix m m O) (h1 : Fintype.card m = 1) (E : A) (δO : O)
    (hE : ρ₁ E = δO • (1 : Matrix m m O)) (p : LeftId O E) (v : LatQ O m ρ₁.toRingHom) :
    incl O E p • v = ((evEM ρ₁ E δO hE p : ↥(Ideal.span ({δO} : Set O))) : O) • v := by sorry
