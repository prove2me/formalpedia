-- Prove2me | Theorems.hex_84.hex_0d.Thm_PI_LocMassTypW_knat_mul
-- name    : PI.LocMassTypW.knat_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:43:11.429828+00:00
-- url     : https://prove2.me/theorems/840dc676-985d-52cb-9141-968350457e1b
-- title:
--   Loc Mass Typ W: knat mul
-- statement:
--   The Loc Mass Typ W construction uses the knat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxStep.lean#L161-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/IdxStep.lean#L161-L167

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

theorem PI.LocMassTypW.knat_mul {r g : ℕ} {P : Frame E n r} {x y : HA (Fv F v) σ J}
    (hx : x ∈ Formalism.L2.SG.TypedSets.Knatv σ J Λ P g v) (hy : y ∈ Formalism.L2.SG.TypedSets.Knatv σ J Λ P g v) :
    x * y ∈ Formalism.L2.SG.TypedSets.Knatv σ J Λ P g v := by sorry
