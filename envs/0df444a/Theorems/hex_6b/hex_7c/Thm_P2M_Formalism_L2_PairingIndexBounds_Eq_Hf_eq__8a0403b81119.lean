-- Prove2me | Theorems.hex_6b.hex_7c.Thm_P2M_Formalism_L2_PairingIndexBounds_Eq_Hf_eq__8a0403b81119
-- name    : P2M_Formalism_L2_PairingIndexBounds_Eq_Hf_eq__8a0403b81119
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:25.171156+00:00
-- url     : https://prove2.me/theorems/6b7c21e7-5a3e-594b-aafc-3c9939dbb28e
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Eq Hf eq  8a0403b81119: P2 M Formalism L2 Pairing Index Bounds Eq Hf eq  8a0403b81119
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Eq Hf eq  8a0403b81119 construction uses the P2 M Formalism L2 Pairing Index Bounds Eq Hf eq  8a0403b81119 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/PullIopOf.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/PullIopOf.lean#L87-L88

import Definitions.hex_59.hex_dd.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_GMConjTranspose
import Definitions.hex_96.hex_16.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PullIopOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : D7}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem P2M_Formalism_L2_PairingIndexBounds_Eq_Hf_eq__8a0403b81119 (T : TaylorLogMetric.Tor D) {N N' : ℕ} (z w : TaylorLogMetric.VC D N N') :
    TaylorLogMetric.Hf D T z w = Ker.formV (TaylorLogMetric.area T.abelian₂) D.what₂.Tau N N' z w := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Eq».«Hf_eq'» := P2M_Formalism_L2_PairingIndexBounds_Eq_Hf_eq__8a0403b81119
