-- Prove2me | Theorems.hex_74.hex_b6.Thm_P2M_PI_LocMassTypW_dV_ne__f1bfc10ebae5
-- name    : P2M_PI_LocMassTypW_dV_ne__f1bfc10ebae5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:39:59.498548+00:00
-- url     : https://prove2.me/theorems/74b69023-1326-5d31-a22f-cf78889946a0
-- title:
--   P2 M PI Loc Mass Typ W d V ne  f1bfc10ebae5: P2 M PI Loc Mass Typ W d V ne  f1bfc10ebae5
-- statement:
--   The P2 M PI Loc Mass Typ W d V ne  f1bfc10ebae5 construction uses the P2 M PI Loc Mass Typ W d V ne  f1bfc10ebae5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxLin.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxLin.lean#L54-L58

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

theorem P2M_PI_LocMassTypW_dV_ne__f1bfc10ebae5 : dV v ≠ 0 := by sorry

alias «PI».«LocMassTypW».«dV_ne'» := P2M_PI_LocMassTypW_dV_ne__f1bfc10ebae5
