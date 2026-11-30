-- Prove2me | Theorems.hex_b2.hex_0f.Thm_PI_LocMassTypW_nat_osmul1
-- name    : PI.LocMassTypW.nat_osmul1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:43:00.233897+00:00
-- url     : https://prove2.me/theorems/b20f5cba-4d13-5c72-a594-70f536b6ceee
-- title:
--   Loc Mass Typ W: nat osmul1
-- statement:
--   The Loc Mass Typ W construction uses the nat osmul1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxStep.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxStep.lean#L67-L70

import Definitions.hex_6a.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxGrp
import Definitions.hex_0b.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxAbs
import Definitions.hex_39.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_IsTopRingTens
import Definitions.hex_61.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxStep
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
  {Λ : Set (Fin n → E)}

theorem PI.LocMassTypW.nat_osmul1 (g : ℕ) (w : Fv F v ⊗[F] E) :
    (g : v.adicCompletionIntegers F) • w = sc (E := E) v (g : Fv F v) * w := by sorry
