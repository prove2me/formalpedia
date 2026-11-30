-- Prove2me | Theorems.hex_c6.hex_68.Thm_P2M_PI_OmLocU_SdB_pairHerm_smul_right__6d24360fa373
-- name    : P2M_PI_OmLocU_SdB_pairHerm_smul_right__6d24360fa373
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:40:05.244143+00:00
-- url     : https://prove2.me/theorems/c668a298-f90c-596f-ad5e-cb2489f556d8
-- title:
--   P2 M PI Om Loc U Sd B pair Herm smul right  6d24360fa373: P2 M PI Om Loc U Sd B pair Herm smul right  6d24360fa373
-- statement:
--   The P2 M PI Om Loc U Sd B pair Herm smul right  6d24360fa373 construction uses the P2 M PI Om Loc U Sd B pair Herm smul right  6d24360fa373 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/PairHermSmulRight.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/PairHermSmulRight.lean#L64-L68

import Mathlib
import Definitions.hex_f9.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_BHRSmulRight
import Definitions.hex_63.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_PairHermSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.SdB
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU PI.VolStabSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))

theorem P2M_PI_OmLocU_SdB_pairHerm_smul_right__6d24360fa373 {a : ℕ} (s : Fv F v) (S T : HermR (Fv F v) σ a) :
    pairHerm (Fv F v) σ a S (s • T) = s * pairHerm (Fv F v) σ a S T := by sorry

alias «PI».«OmLocU».«SdB».«pairHerm_smul_right'» := P2M_PI_OmLocU_SdB_pairHerm_smul_right__6d24360fa373
