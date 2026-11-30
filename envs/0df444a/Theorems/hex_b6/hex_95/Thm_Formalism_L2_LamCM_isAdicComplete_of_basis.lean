-- Prove2me | Theorems.hex_b6.hex_95.Thm_Formalism_L2_LamCM_isAdicComplete_of_basis
-- name    : Formalism.L2.LamCM.isAdicComplete_of_basis
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T08:38:56.101918+00:00
-- url     : https://prove2.me/theorems/b69598a3-8e4e-4ebd-a117-940f0bd0f388
-- title:
--   Lam CM: is Adic Complete of basis
-- statement:
--   The Lam CM construction uses the is Adic Complete of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CMDeterminantIdeals/CMIdealValuations/ExistsMonicIrreducibleCardGt.lean#L63-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CMDeterminantIdeals/CMIdealValuations/ExistsMonicIrreducibleCardGt.lean#L63-L87

import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_bc.hex_62.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_ExistsMonicIrreducibleCardGt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LamCM
open Polynomial IsLocalRing

theorem Formalism.L2.LamCM.isAdicComplete_of_basis {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]
    (I : Ideal R) (b : Module.Basis ι R M) (h : IsAdicComplete I R) : IsAdicComplete I M := by sorry
