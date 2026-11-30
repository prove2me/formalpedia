-- Prove2me | Theorems.hex_da.hex_b3.Thm_P2M_PI_OmLocU_Red_resAlg_of__37c182d5c6cc
-- name    : P2M_PI_OmLocU_Red_resAlg_of__37c182d5c6cc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:28:43.398777+00:00
-- url     : https://prove2.me/theorems/dab315bc-3894-59f6-972a-ff3e97be9b1c
-- title:
--   P2 M PI Om Loc U Red res Alg of  37c182d5c6cc: P2 M PI Om Loc U Red res Alg of  37c182d5c6cc
-- statement:
--   The P2 M PI Om Loc U Red res Alg of  37c182d5c6cc construction uses the P2 M PI Om Loc U Red res Alg of  37c182d5c6cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/QSplitHolds.lean#L191-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/QSplitHolds.lean#L191-L290

import Mathlib
import Definitions.hex_68.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IdemCases
import Definitions.hex_6b.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_QSplitHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.Red
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Formalism.UG
open PI.VolStabSW PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
set_option linter.deprecated false

theorem P2M_PI_OmLocU_Red_resAlg_of__37c182d5c6cc (hQ : ResQ σ J ψ v) (hE : EtaLink σ J ψ v) : ResAlg σ J ψ v := by sorry

alias «PI».«OmLocU».«Red».«resAlg_of'» := P2M_PI_OmLocU_Red_resAlg_of__37c182d5c6cc
