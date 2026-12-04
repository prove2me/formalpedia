-- Prove2me | Theorems.hex_75.hex_de.Thm_Formalism_L2_KerInert_RepFrob_norm_nat_coprime
-- name    : Formalism.L2.KerInert.RepFrob.norm_nat_coprime
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:55:28.25181+00:00
-- url     : https://prove2.me/theorems/75de2388-1b92-5d3c-993e-c6b6685721f8
-- title:
--   Rep Frob: norm nat coprime
-- statement:
--   The Rep Frob construction uses the norm nat coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrob.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrob.lean#L40-L44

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

theorem Formalism.L2.KerInert.RepFrob.norm_nat_coprime {N : ℕ} (hc : Nat.Coprime N p) : ‖(N : ℂ_[p])‖ = 1 := by sorry
