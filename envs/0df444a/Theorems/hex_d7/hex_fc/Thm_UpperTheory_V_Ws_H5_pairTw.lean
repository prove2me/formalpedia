-- Prove2me | Theorems.hex_d7.hex_fc.Thm_UpperTheory_V_Ws_H5_pairTw
-- name    : UpperTheory.V.Ws.H5.pairTw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:38:52.500576+00:00
-- url     : https://prove2.me/theorems/d7fccb55-3ec8-5704-89c6-58a74ddf9cb6
-- title:
--   H5: pair Tw
-- statement:
--   The H5 construction uses the pair Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/TwistedFourierKernels/PairTw.lean#L40-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/TwistedFourierKernels/PairTw.lean#L40-L96

import Definitions.hex_e5.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_IsTwistTwD
import Definitions.hex_da.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_LamSmul
import Definitions.hex_62.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_TwistedFourierKernels_PairTw
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_34.Thm_UpperTheory_V_Ws_H5_TwMap_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Ws.H5

theorem UpperTheory.V.Ws.H5.pairTw :
    ∀ {l : ℕ} [Fact l.Prime] {F : GFrame l} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] {n : ℕ} {r : Resid F O n} {R : Type} [CommRing R] [Algebra O R] [IsCO O R] (p : Pair r R) (γ : F.G₀ →* Rˣ), TwCh F γ → ∃ p' : Pair r R, p'.D = twD p.D γ ∧ ∀ v i, p'.ψ v i = p.ψ v i * γ.comp (F.φ v) := by sorry
