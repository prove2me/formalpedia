-- Prove2me | Theorems.hex_ab.hex_69.Thm_PI_IwaMeasEx_Nrm_mem_uO
-- name    : PI.IwaMeasEx.Nrm.mem_uO
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:34:20.732127+00:00
-- url     : https://prove2.me/theorems/ab69ba8a-a8ce-585f-a3a0-9d415c4a72e0
-- title:
--   Nrm: mem u O
-- statement:
--   The Nrm construction uses the mem u O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/AlgebraMapIntMemIntAd.lean#L210-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/AlgebraMapIntMemIntAd.lean#L210-L239

import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Nrm
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open Formalism.MainNotions.S
open Formalism.L2.S.S7.GLOne
variable (I : AutInst)

theorem PI.IwaMeasEx.Nrm.mem_uO (u : (AEf I)ˣ) : ∃ N : ℕ, 1 ≤ N ∧ (N : I.E) ∈ cid I u ∧ ∀ x : AEf I,
    ((u⁻¹ : (AEf I)ˣ) : AEf I) * x ∈ IntAf I.F I.E →
    ∃ b ∈ cid I u, ∃ z ∈ IntAf I.F I.E, x = iE I b + iE I N * z := by sorry
