-- Prove2me | Theorems.hex_af.hex_9f.Thm_MassDataMassesW_massUnfold_gen
-- name    : MassDataMassesW.massUnfold_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:38:56.730525+00:00
-- url     : https://prove2.me/theorems/af9f8b84-040f-5c97-8ee5-fa300255c0e4
-- title:
--   Mass Data Masses W: mass Unfold gen
-- statement:
--   The Mass Data Masses W construction uses the mass Unfold gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MeasurePrjFPreimage.lean#L222-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MeasurePrjFPreimage.lean#L222-L242

import Mathlib
import Definitions.hex_d6.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_BcTensMapInclR
import Definitions.hex_4c.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoAF
import Definitions.hex_a6.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MeasurePrjFPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Set
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal Pointwise Matrix
open MassDataMassesW
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r)
variable [FiniteDimensional F E]

theorem MassDataMassesW.massUnfold_gen [NumberField E] (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (M : MeasW σ J P)
    (hM : M.IsTextNorm) (U : Subgroup (Hsub (Af F) σ J P)) (hU : MeasurableSet (U : Set (Hsub (Af F) σ J P)))
    (hfin : Formalism.L2.SG.TypedSets.MassFinite (G := ↥(Hsub (Af F) σ J P)) ((HFinIn (Af F) σ J : Subgroup (HA (Af F) σ J)).subgroupOf (Hsub (Af F) σ J P)) U)
    (𝓕 : Set (Hsub (AF F) σ J P)) (h𝓕 : IsFundamentalDomain (ratOf (K := Hsub (AF F) σ J P)) 𝓕 M.μH) :
    M.μH 𝓕 = M.μHinf univ * M.μHf U *
      ENNReal.ofReal (Formalism.L2.SG.TypedSets.massCl (G := ↥(Hsub (Af F) σ J P)) ((HFinIn (Af F) σ J : Subgroup (HA (Af F) σ J)).subgroupOf (Hsub (Af F) σ J P)) U) := by sorry
