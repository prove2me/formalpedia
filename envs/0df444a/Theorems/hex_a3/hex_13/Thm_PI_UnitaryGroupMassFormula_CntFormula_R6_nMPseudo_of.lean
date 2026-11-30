-- Prove2me | Theorems.hex_a3.hex_13.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_nMPseudo_of
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.nMPseudo_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:54:39.101218+00:00
-- url     : https://prove2.me/theorems/a3130855-bbe0-5100-9afe-f2ebfd8164b6
-- title:
--   R6: n MPseudo of
-- statement:
--   The R6 construction uses the n MPseudo of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/NMPseudoOf.lean#L13-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/NMPseudoOf.lean#L13-L51

import Mathlib
import Definitions.hex_b0.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_JordanExists
import Definitions.hex_9a.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_NMPseudoOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.L2.SG.Pf.Cnt
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
open Formalism.HermitianLattices.Ext.L3

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.nMPseudo_of (hE : JordanExists) (hD : DetLocal) (hC : CountExt) (hA : NormAssembly) : NMPseudo := by sorry
