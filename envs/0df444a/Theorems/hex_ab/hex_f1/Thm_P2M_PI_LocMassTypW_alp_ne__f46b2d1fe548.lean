-- Prove2me | Theorems.hex_ab.hex_f1.Thm_P2M_PI_LocMassTypW_alp_ne__f46b2d1fe548
-- name    : P2M_PI_LocMassTypW_alp_ne__f46b2d1fe548
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:39:58.762864+00:00
-- url     : https://prove2.me/theorems/abf1b27a-2545-5160-b1d4-589e82d865b2
-- title:
--   P2 M PI Loc Mass Typ W alp ne  f46b2d1fe548: P2 M PI Loc Mass Typ W alp ne  f46b2d1fe548
-- statement:
--   The P2 M PI Loc Mass Typ W alp ne  f46b2d1fe548 construction uses the P2 M PI Loc Mass Typ W alp ne  f46b2d1fe548 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxLin.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxLin.lean#L60-L64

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

theorem P2M_PI_LocMassTypW_alp_ne__f46b2d1fe548 (r : ℕ) (a : Fin (r + 1)) : alp v r a ≠ 0 := by sorry

alias «PI».«LocMassTypW».«alp_ne'» := P2M_PI_LocMassTypW_alp_ne__f46b2d1fe548
