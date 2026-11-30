-- Prove2me | Theorems.hex_be.hex_2a.Thm_Formalism_IrreducibleCountingLemmas_Z_brauer_nesbitt
-- name    : Formalism.IrreducibleCountingLemmas.Z.brauer_nesbitt
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T22:46:04.973194+00:00
-- url     : https://prove2.me/theorems/be2abec4-51bd-43b1-bb12-950fe1193476
-- title:
--   Z: brauer nesbitt
-- statement:
--   The Z construction uses the brauer nesbitt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/ZBrauerNesbitt.lean#L452-L464
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/ZBrauerNesbitt.lean#L452-L464

import Definitions.hex_f2.hex_35.Def_Formalism_PadicSubsetSums_StableGradedCounts_ZBrauerNesbittAlg
import Definitions.hex_53.hex_fb.Def_Lemmata_ScalarExtension_Scal
import Definitions.hex_ae.hex_e9.Def_Formalism_PadicSubsetSums_StableGradedCounts_ZBrauerNesbitt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.Z

theorem Formalism.IrreducibleCountingLemmas.Z.brauer_nesbitt : BrauerNesbitt := by sorry
