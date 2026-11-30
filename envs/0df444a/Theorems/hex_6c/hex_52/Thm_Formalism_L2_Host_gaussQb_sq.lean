-- Prove2me | Theorems.hex_6c.hex_52.Thm_Formalism_L2_Host_gaussQb_sq
-- name    : Formalism.L2.Host.gaussQb_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T18:53:28.40321+00:00
-- url     : https://prove2.me/theorems/6c52ca3b-f9ba-448d-8243-bc1249c1f86f
-- title:
--   Host: gauss Qb sq
-- statement:
--   The Host construction uses the gauss Qb sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/PowValCast.lean#L46-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/PowValCast.lean#L46-L62

import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_a2.hex_20.Def_Formalism_LocalToGlobal_UnitaryNorms_PowValCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField NumberField
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
variable (q : ℕ) [Fact q.Prime]
variable {q}

theorem Formalism.L2.Host.gaussQb_sq (hq : q % 4 = 3) {w : Qb} (hw : IsPrimitiveRoot w q) :
    gaussQb q hw ^ 2 = ((-(q : ℤ) : ℤ) : Qb) := by sorry
