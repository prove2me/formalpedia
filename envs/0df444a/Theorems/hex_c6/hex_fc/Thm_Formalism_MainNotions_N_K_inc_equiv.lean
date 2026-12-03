-- Prove2me | Theorems.hex_c6.hex_fc.Thm_Formalism_MainNotions_N_K_inc_equiv
-- name    : Formalism.MainNotions.N.K.inc_equiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:36:12.61045+00:00
-- url     : https://prove2.me/theorems/c6fc5c3a-1102-5af9-b640-28553f18c0ab
-- title:
--   K: inc equiv
-- statement:
--   The K construction uses the inc equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L305-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L305-L307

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

theorem Formalism.MainNotions.N.K.inc_equiv (r : G →* A) (χ : G →* T'ˣ) (e₁ : A) (ε : G →* Oˣ) (g : G) (b : FirstSummandSubmodule O e₁) :
    (FirstSummandSubmodule O e₁).subtype (firstSummandRep O r χ e₁ ε g b) =
      ((ε g : Oˣ) : O) • (((χ g : T'ˣ) : T') • ((FirstSummandSubmodule O e₁).subtype b * r g⁻¹)) := by sorry
