-- Prove2me | Theorems.hex_c5.hex_d2.Thm_Formalism_L2_PairingIndexBounds_Eq_e3a
-- name    : Formalism.L2.PairingIndexBounds.Eq.e3a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:32:05.950631+00:00
-- url     : https://prove2.me/theorems/c5d22b80-95c0-5f14-9e2c-79b7bcd9dd2d
-- title:
--   Eq: e3a
-- statement:
--   The Eq construction uses the e3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/ReductionOf.lean#L16-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/ReductionOf.lean#L16-L46

import Definitions.hex_8c.hex_a7.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_CharacterFactorUnitaryAction
import Definitions.hex_3b.hex_32.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_ReductionOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {B : Ker.Base D cc δ}

theorem Formalism.L2.PairingIndexBounds.Eq.e3a (hP : PullIop D B.tor) (hTL : Tr0L D B.tor) (hSm : SmulSD D) (hL : B.LatAll) (hJ : J1 B)
    {N N' : ℕ} (hN : Even N) (hN' : Even N') (h0 : B.ThZeroMem N N') :
    letI := D.host.cmStar
    ∀ (γ : Matrix.unitaryGroup (Fin N) D.host.E) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
      (X : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), SD D L → SD D X →
    TaylorLogMetric.pull D B.tor (γ : Matrix (Fin N) (Fin N) D.host.E) (1 : Matrix (Fin N') (Fin N') D.host.E) (B.thMoved N N' L X) =
      (∏ τ : D.what₂.Tau, TaylorLogMetric.embT D τ (star (γ : Matrix (Fin N) (Fin N) D.host.E).det)) ^ (N' / 2) •
        B.thMoved N N' (SDLat.smulLat (γ : Matrix (Fin N) (Fin N) D.host.E) L) X := by sorry
