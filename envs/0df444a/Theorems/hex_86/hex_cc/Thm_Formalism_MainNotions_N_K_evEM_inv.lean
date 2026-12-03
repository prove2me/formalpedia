-- Prove2me | Theorems.hex_86.hex_cc.Thm_Formalism_MainNotions_N_K_evEM_inv
-- name    : Formalism.MainNotions.N.K.evEM_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:36:12.028151+00:00
-- url     : https://prove2.me/theorems/86cc7353-c1a1-5b7f-8fa9-1f9534c2cf09
-- title:
--   K: ev EM inv
-- statement:
--   The K construction uses the ev EM inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L217-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L217-L223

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

theorem Formalism.MainNotions.N.K.evEM_inv {T' G : Type} [CommRing T'] [Algebra T' A] [Group G] (r : G →* A) (χ : G →* T'ˣ)
    (ρ₁ : A →ₐ[O] Matrix m m O) (E : A) (δO : O) (hE : ρ₁ E = δO • (1 : Matrix m m O))
    (hu : ∀ g (v : LatQ O m ρ₁.toRingHom), uElt r χ g • v = v) (g : G) (p : LeftId O E) :
    evEM ρ₁ E δO hE (uElt r χ g • p) = evEM ρ₁ E δO hE p := by sorry
