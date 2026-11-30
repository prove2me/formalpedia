-- Prove2me | Theorems.hex_c6.hex_8a.Thm_PI_LocMassTypW_oev_zero
-- name    : PI.LocMassTypW.oev_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:32:47.369665+00:00
-- url     : https://prove2.me/theorems/c68ac860-3887-4697-985c-4f716393963b
-- title:
--   Loc Mass Typ W: oev zero
-- statement:
--   The Loc Mass Typ W construction uses the oev zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxLin.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxLin.lean#L20-L21

import Definitions.hex_47.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_Development
import Definitions.hex_9c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanMulMem
import Definitions.hex_94.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}

theorem PI.LocMassTypW.oev_zero : (0 : Fv F v ⊗[F] E) ∈ OEv (E := E) v := by sorry
