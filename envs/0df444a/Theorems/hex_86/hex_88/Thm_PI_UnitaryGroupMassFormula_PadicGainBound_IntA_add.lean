-- Prove2me | Theorems.hex_86.hex_88.Thm_PI_UnitaryGroupMassFormula_PadicGainBound_IntA_add
-- name    : PI.UnitaryGroupMassFormula.PadicGainBound.IntA_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:57:22.286703+00:00
-- url     : https://prove2.me/theorems/868856f9-15c6-5772-b51f-5269678989bf
-- title:
--   Padic Gain Bound: Int A add
-- statement:
--   The Padic Gain Bound construction uses the Int A add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/SubstitutionBound.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CongruenceGainBound/SubstitutionBound.lean#L45-L47

import Definitions.hex_83.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_Struct
import Definitions.hex_0c.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CongruenceGainBound_SubstitutionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.KernelEntryData Finset
open Formalism.MainNotions.G hiding al g0 gam lg rho
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.PadicGainBound
variable {σ τ Kc : Type} [Field Kc] (Oc : Subring Kc)

theorem PI.UnitaryGroupMassFormula.PadicGainBound.IntA_add {F G : MvPowerSeries σ (MvPolynomial τ Kc)} (hF : IntA Oc F) (hG : IntA Oc G) :
    IntA Oc (F + G) := by sorry
