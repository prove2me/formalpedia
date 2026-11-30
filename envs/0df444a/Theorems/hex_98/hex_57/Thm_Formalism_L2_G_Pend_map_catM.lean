-- Prove2me | Theorems.hex_98.hex_57.Thm_Formalism_L2_G_Pend_map_catM
-- name    : Formalism.L2.G.Pend.map_catM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:41:17.464349+00:00
-- url     : https://prove2.me/theorems/98572342-fe2a-4d01-8c8a-b98c2acff75f
-- title:
--   Pend: map cat M
-- statement:
--   The Pend construction uses the map cat M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L125-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L125-L129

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
variable {R : Type*} [CommRing R]

theorem Formalism.L2.G.Pend.map_catM {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ} (l : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (x : Fin n → ℕ → R) : (catM l A x).map f = catM l (A.map f) (fun a i => f (x a i)) := by sorry
