-- Prove2me | Theorems.hex_4f.hex_72.Thm_PI_EtaInfGenW_single
-- name    : PI.EtaInfGenW.single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:23:21.804918+00:00
-- url     : https://prove2.me/theorems/4f72270c-af3e-44f1-9bb0-28ee2c093b30
-- title:
--   Eta Inf Gen W: single
-- statement:
--   The Eta Inf Gen W construction uses the single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteEtaGenerators/CompEqEmbedding.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteEtaGenerators/CompEqEmbedding.lean#L26-L35

import Definitions.hex_63.hex_7b.Def_Formalism_PeriodIntegrals_EtaInfGen
import Definitions.hex_ee.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteEtaGenerators_CompEqEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host
open PI PI.EtaInfGenW
variable {L : Type} [Field L] [NumberField L] {F : Type} [Field F] [NumberField F] [Algebra F L]

theorem PI.EtaInfGenW.single (φ : L →+* ℂ) (w : InfinitePlace F) (hw : w.IsReal)
    (h : (InfinitePlace.mk φ).comap (algebraMap F L) = w) (k : Fˣ) :
    φ ((upF F k : Lˣ) : L) / ((‖φ ((upF F k : Lˣ) : L)‖ : ℝ) : ℂ) = ((etaInf F w k : ℂˣ) : ℂ) := by sorry
