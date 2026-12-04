-- Prove2me | Theorems.hex_c4.hex_8d.Thm_P2M_PI_OmVd_MeasP__9b4956a0faa6
-- name    : P2M_PI_OmVd_MeasP__9b4956a0faa6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:37.531268+00:00
-- url     : https://prove2.me/theorems/c48d96ba-8662-590d-9e7e-f2abb6f29333
-- title:
--   P2 M PI Om Vd Meas P  9b4956a0faa6: P2 M PI Om Vd Meas P  9b4956a0faa6
-- statement:
--   The P2 M PI Om Vd Meas P  9b4956a0faa6 construction uses the P2 M PI Om Vd Meas P  9b4956a0faa6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/OmVBadTOfFourX.lean#L94-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/OmVBadTOfFourX.lean#L94-L113

import Mathlib
import Definitions.hex_5d.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTOfStepsX
import Definitions.hex_9f.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVBadTOfFourX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmVd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem P2M_PI_OmVd_MeasP__9b4956a0faa6 (a : ℕ) (Y : TupV (E := E) v n a) : MeasP σ J ψ v Λ a Y := by sorry

alias «PI».«OmVd».«MeasP₂» := P2M_PI_OmVd_MeasP__9b4956a0faa6
