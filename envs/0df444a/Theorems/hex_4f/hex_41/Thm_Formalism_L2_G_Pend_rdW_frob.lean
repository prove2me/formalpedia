-- Prove2me | Theorems.hex_4f.hex_41.Thm_Formalism_L2_G_Pend_rdW_frob
-- name    : Formalism.L2.G.Pend.rdW_frob
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:56.119737+00:00
-- url     : https://prove2.me/theorems/4f41726e-dd33-5a2e-adc6-5fcccac983f6
-- title:
--   Pend: rd W frob
-- statement:
--   The Pend construction uses the rd W frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ConditionIffAdditiveMaps.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ConditionIffAdditiveMaps.lean#L74-L76

import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_4c.hex_00.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ConditionIffAdditiveMaps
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

theorem Formalism.L2.G.Pend.rdW_frob (x : WQ p n) : rdW p n (WittVector.frobenius x) = sigW p (rdW p n x) := by sorry
