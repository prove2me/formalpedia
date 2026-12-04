-- Prove2me | Theorems.hex_d6.hex_8d.Thm_Formalism_L2_KerInert_RepFrob_eq_one_of_root
-- name    : Formalism.L2.KerInert.RepFrob.eq_one_of_root
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:53:39.12901+00:00
-- url     : https://prove2.me/theorems/d68d4c56-888a-5c52-9e6c-1e6181d4f21a
-- title:
--   Rep Frob: eq one of root
-- statement:
--   The Rep Frob construction uses the eq one of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrob.lean#L46-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrob.lean#L46-L78

import Definitions.hex_ce.hex_28.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameInt
import Definitions.hex_6f.hex_63.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_FinalFree
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Definitions.hex_48.hex_0d.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_FrobeniusSqIterateTeichmuller
import Definitions.hex_6c.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrob
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.KerInert.RepFrame
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.L2.KerInert.RepFrob.eq_one_of_root {u : ℂ_[p]} {N : ℕ} (hc : Nat.Coprime N p) (hu : u ^ N = 1) (h1 : ‖u - 1‖ < 1) :
    u = 1 := by sorry
