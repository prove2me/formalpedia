-- Prove2me | Theorems.hex_ad.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_initMinor_id_eq_lpMinor
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.initMinor_id_eq_lpMinor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:18:28.232643+00:00
-- url     : https://prove2.me/theorems/aded6e2b-11c0-58cd-a347-6669674a5cc6
-- title:
--   Trace Integrality: init Minor id eq lp Minor
-- statement:
--   The Trace Integrality construction uses the init Minor id eq lp Minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/InitMinorIdEqLpMinor.lean#L167-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/InitMinorIdEqLpMinor.lean#L167-L170

import Definitions.hex_83.hex_b8.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColAddGenCastSuccRename
import Definitions.hex_0a.hex_cf.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_XiNorm
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_23.hex_5e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_InitMinorIdEqLpMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.initMinor_id_eq_lpMinor (R : Type) [CommRing R] (m : ℕ) :
    initMinor R (r := m) (n := m) (s := m) id le_rfl = lpMinor R (r := m) (n := m) m le_rfl le_rfl := by sorry
