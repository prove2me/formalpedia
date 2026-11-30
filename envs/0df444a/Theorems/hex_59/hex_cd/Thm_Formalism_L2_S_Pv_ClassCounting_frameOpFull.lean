-- Prove2me | Theorems.hex_59.hex_cd.Thm_Formalism_L2_S_Pv_ClassCounting_frameOpFull
-- name    : Formalism.L2.S.Pv.ClassCounting.frameOpFull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:37:44.166134+00:00
-- url     : https://prove2.me/theorems/59cd0be8-9ce3-4260-8413-3a63f0ecb655
-- title:
--   Class Counting: frame Op Full
-- statement:
--   The Class Counting construction uses the frame Op Full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/FrameOpFull.lean#L14-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/FrameOpFull.lean#L14-L158

import Definitions.hex_41.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_DdSPowLeOne
import Definitions.hex_be.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FrameOpFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.ClassCounting
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.TermsAtPtFiniteW
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW PI.TermsAtPtFiniteW.FrameW Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.S.Pv.ClassCounting.frameOpFull (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hΛ : IsRowLat D F0 Λ)
    (B : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E))
    (hBlo : ∀ i j, j < i → B i j = 0) (hBd : ∀ i, B i i = 1) :
    ∃ n ∈ NLam Λ (lf D F0), ∀ j,
      n (frame (lf D F0) j) = ∑ c, ((B c j : 𝓞 D.host.E) : D.host.E) • frame (lf D F0) c := by sorry
