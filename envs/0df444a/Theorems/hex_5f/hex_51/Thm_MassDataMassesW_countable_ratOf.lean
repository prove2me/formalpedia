-- Prove2me | Theorems.hex_5f.hex_51.Thm_MassDataMassesW_countable_ratOf
-- name    : MassDataMassesW.countable_ratOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:54:56.69303+00:00
-- url     : https://prove2.me/theorems/5f5155ed-d6a8-5afb-8e18-47ba8d29cc17
-- title:
--   Mass Data Masses W: countable rat Of
-- statement:
--   The Mass Data Masses W construction uses the countable rat Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/CountableRatOf.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/CountableRatOf.lean#L15-L23

import Mathlib
import Definitions.hex_76.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NVolAllOf
import Definitions.hex_59.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoClose
import Definitions.hex_e8.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_UnfoldAbs
import Definitions.hex_bd.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_Unimod
import Definitions.hex_56.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_CountableRatOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets
open MassDataMassesW

theorem MassDataMassesW.countable_ratOf {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (K : Subgroup (HA (AF F) σ J)) :
    Countable (ratOf (K := K)) := by sorry
