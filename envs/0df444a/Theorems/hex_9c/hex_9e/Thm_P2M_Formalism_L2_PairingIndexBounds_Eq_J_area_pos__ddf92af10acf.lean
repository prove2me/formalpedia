-- Prove2me | Theorems.hex_9c.hex_9e.Thm_P2M_Formalism_L2_PairingIndexBounds_Eq_J_area_pos__ddf92af10acf
-- name    : P2M_Formalism_L2_PairingIndexBounds_Eq_J_area_pos__ddf92af10acf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:16:19.976453+00:00
-- url     : https://prove2.me/theorems/9c9edd0c-5404-5926-8493-875774a1c7e2
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Eq J area pos  ddf92af10acf: P2 M Formalism L2 Pairing Index Bounds Eq J area pos  ddf92af10acf
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Eq J area pos  ddf92af10acf construction uses the P2 M Formalism L2 Pairing Index Bounds Eq J area pos  ddf92af10acf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/MemStandardThetaLatticeIffAdelicIdeal.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/MemStandardThetaLatticeIffAdelicIdeal.lean#L79-L84

import Definitions.hex_de.hex_46.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ConstCopies
import Definitions.hex_96.hex_16.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PullIopOf
import Definitions.hex_c8.hex_d6.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_MemStandardThetaLatticeIffAdelicIdeal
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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Ker.Base D cc δ)
include B

theorem P2M_Formalism_L2_PairingIndexBounds_Eq_J_area_pos__ddf92af10acf : 0 < TaylorLogMetric.area (TaylorLogMetric.tor0 D cc δ).abelian₂ := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«Eq».«J».«area_pos'» := P2M_Formalism_L2_PairingIndexBounds_Eq_J_area_pos__ddf92af10acf
