-- Prove2me | Theorems.hex_be.hex_40.Thm_P2M_PI_OmLocU_countU_of_bas__3c328f805454
-- name    : P2M_PI_OmLocU_countU_of_bas__3c328f805454
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:40:05.318326+00:00
-- url     : https://prove2.me/theorems/be40de25-1844-509a-9295-646b3ad907c0
-- title:
--   P2 M PI Om Loc U count U of bas  3c328f805454: P2 M PI Om Loc U count U of bas  3c328f805454
-- statement:
--   The P2 M PI Om Loc U count U of bas  3c328f805454 construction uses the P2 M PI Om Loc U count U of bas  3c328f805454 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/MeasUOfBas.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/MeasUOfBas.lean#L73-L76

import Mathlib
import Definitions.hex_c7.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CountUOfBas
import Definitions.hex_1d.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MeasUOfBas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem P2M_PI_OmLocU_countU_of_bas__3c328f805454 (a : ℕ) (Y : TupV (E := E) v n a)
    (hB : LatBasO σ J ψ v Λ a Y) (hQ : ResIdx v) (hR : RedU σ J ψ v Λ a Y) : CountU σ J ψ v Λ a Y := by sorry

alias «PI».«OmLocU».«countU_of_bas'» := P2M_PI_OmLocU_countU_of_bas__3c328f805454
