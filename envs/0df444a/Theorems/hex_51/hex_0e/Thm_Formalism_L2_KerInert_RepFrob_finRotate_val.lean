-- Prove2me | Theorems.hex_51.hex_0e.Thm_Formalism_L2_KerInert_RepFrob_finRotate_val
-- name    : Formalism.L2.KerInert.RepFrob.finRotate_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:54:03.301926+00:00
-- url     : https://prove2.me/theorems/510e9986-5c91-5b38-8e19-ebb19133e95d
-- title:
--   Rep Frob: fin Rotate val
-- statement:
--   The Rep Frob construction uses the fin Rotate val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrob.lean#L171-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrob.lean#L171-L174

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

theorem Formalism.L2.KerInert.RepFrob.finRotate_val : ∀ {n : ℕ} (s : Fin n), ((finRotate n s : Fin n) : ℕ) = (s.val + 1) % n
  := by sorry
