-- Prove2me | Theorems.hex_93.hex_8f.Thm_PI_ScRefExists_PPA_intE_smul_mem_L
-- name    : PI.ScRefExists.PPA.intE_smul_mem_L
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T08:23:24.605343+00:00
-- url     : https://prove2.me/theorems/938fc53f-734a-4c1f-bd32-ed19e48ef0b2
-- title:
--   PPA: int E smul mem L
-- statement:
--   The PPA construction uses the int E smul mem L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeReferenceFrame/NatCastSmulMemL.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeReferenceFrame/NatCastSmulMemL.lean#L78-L80

import Mathlib
import Definitions.hex_9b.hex_8d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_PPAssemble
import Definitions.hex_ff.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_NatCastSmulMemL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S IsDedekindDomain
open PI PI.ScRefExists PI.ScRefExists.PPA
open PI.ScRefExists.Sk
variable (I : Formalism.MainNotions.S.AutInst)

theorem PI.ScRefExists.PPA.intE_smul_mem_L (a : 𝓞 I.E) {x : Fin I.n → I.E} (hx : x ∈ I.L) : (a : I.E) • x ∈ I.L := by sorry
