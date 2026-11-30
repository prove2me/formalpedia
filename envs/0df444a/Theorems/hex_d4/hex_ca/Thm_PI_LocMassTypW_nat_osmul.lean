-- Prove2me | Theorems.hex_d4.hex_ca.Thm_PI_LocMassTypW_nat_osmul
-- name    : PI.LocMassTypW.nat_osmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:26:51.199107+00:00
-- url     : https://prove2.me/theorems/d4ca01ed-1ac6-577e-b3af-568bbeee9091
-- title:
--   Loc Mass Typ W: nat osmul
-- statement:
--   The Loc Mass Typ W construction uses the nat osmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxLin.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxLin.lean#L50-L52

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

theorem PI.LocMassTypW.nat_osmul (g : ℕ) (z : Fin n → Fv F v ⊗[F] E) :
    (g : v.adicCompletionIntegers F) • z = sc (E := E) v (g : Fv F v) • z := by sorry
