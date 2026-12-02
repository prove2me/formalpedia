-- Prove2me | Theorems.hex_91.hex_f9.Thm_Formalism_L2_G_Pend_colHt_le
-- name    : Formalism.L2.G.Pend.colHt_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T11:35:37.332323+00:00
-- url     : https://prove2.me/theorems/91f91504-b691-527f-ac44-da1e5fcacdea
-- title:
--   Pend: col Ht le
-- statement:
--   The Pend construction uses the col Ht le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L340-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L340-L352

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.L2.G.Pend.colHt_le (v : X.Pl) (j : ℕ) (s : Fin (X.G.P.n' v)) (k : ℕ) : X.colHt v (j + 1) s k ≤ NN X.G.P.m X.t j := by sorry
