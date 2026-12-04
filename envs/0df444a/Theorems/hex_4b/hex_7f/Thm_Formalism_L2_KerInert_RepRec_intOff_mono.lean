-- Prove2me | Theorems.hex_4b.hex_7f.Thm_Formalism_L2_KerInert_RepRec_intOff_mono
-- name    : Formalism.L2.KerInert.RepRec.intOff_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:05:12.949138+00:00
-- url     : https://prove2.me/theorems/4b7f624b-13c8-589d-8a87-0cbfac0462d3
-- title:
--   Rep Rec: int Off mono
-- statement:
--   The Rep Rec construction uses the int Off mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepDataRec.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepDataRec.lean#L10-L11

import Definitions.hex_e7.hex_99.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepRec
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepRec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker

theorem Formalism.L2.KerInert.RepRec.intOff_mono {S S' : Finset ℕ} (hSS : S ⊆ S') {r : ℂ} (h : IntOff S r) : IntOff S' r := by sorry
