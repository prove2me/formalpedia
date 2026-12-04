-- Prove2me | Theorems.hex_50.hex_e3.Thm_Formalism_L2_KerInert_thFourInt_of
-- name    : Formalism.L2.KerInert.thFourInt_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:04:58.240232+00:00
-- url     : https://prove2.me/theorems/50e3c026-ddb8-5bd4-ae32-125365399e22
-- title:
--   Ker Inert: th Four Int of
-- statement:
--   The Ker Inert construction uses the th Four Int of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ThFourIntOf.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ThFourIntOf.lean#L9-L17

import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_22.hex_01.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ThFourIntOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker

theorem Formalism.L2.KerInert.thFourInt_of (hA : OneCopyLoc) (hB : LocInv) (hC : FourProd) (hD : GlobONB) (hE : AlgZero) : ThFourInt := by sorry
