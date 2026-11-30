-- Prove2me | Theorems.hex_c7.hex_ff.Thm_LocMassOrdSF_isOpen_indep
-- name    : LocMassOrdSF.isOpen_indep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:51:51.724737+00:00
-- url     : https://prove2.me/theorems/c7ff5e7c-8763-52c8-9269-407b2a8862e8
-- title:
--   Loc Mass Ord SF: is Open indep
-- statement:
--   The Loc Mass Ord SF construction uses the is Open indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/SelfDualMeasureSFinite.lean#L279-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassOrder/SelfDualMeasureSFinite.lean#L279-L282

import Definitions.hex_f5.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_Development
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdSF
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain Topology Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem LocMassOrdSF.isOpen_indep (v : HeightOneSpectrum (𝓞 F)) (n a : ℕ) :
    IsOpen (IndepV (E := E) (n := n) v a) := by sorry
