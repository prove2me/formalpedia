-- Prove2me | Theorems.hex_c1.hex_56.Thm_P2M_Formalism_L2_G_Pend_embLC_int__1d51604ae708
-- name    : P2M_Formalism_L2_G_Pend_embLC_int__1d51604ae708
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:00:44.717567+00:00
-- url     : https://prove2.me/theorems/c1566e1c-6552-50f0-a694-9f88919ed735
-- title:
--   P2 M Formalism L2 G Pend emb LC int  1d51604ae708: P2 M Formalism L2 G Pend emb LC int  1d51604ae708
-- statement:
--   The P2 M Formalism L2 G Pend emb LC int  1d51604ae708 construction uses the P2 M Formalism L2 G Pend emb LC int  1d51604ae708 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ConditionIffAdditiveMaps.lean#L94-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ConditionIffAdditiveMaps.lean#L94-L95

import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_4c.hex_00.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ConditionIffAdditiveMaps
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ} (L : IntermediateField (KO p n) (Om p n)) [FiniteDimensional (KO p n) L]

theorem P2M_Formalism_L2_G_Pend_embLC_int__1d51604ae708 (x : OL p n L) : ‖embLC (k0ToC p) L (algebraMap (OL p n L) L x)‖ ≤ 1 := by sorry

alias «Formalism».«L2».«G».«Pend».«embLC_int'» := P2M_Formalism_L2_G_Pend_embLC_int__1d51604ae708
