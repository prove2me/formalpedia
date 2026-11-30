-- Prove2me | Theorems.hex_da.hex_30.Thm_P2M_PI_OmLocU_NormOneUnitFixedPoints_sigR_sc__ac17181b60ed
-- name    : P2M_PI_OmLocU_NormOneUnitFixedPoints_sigR_sc__ac17181b60ed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:58:04.227379+00:00
-- url     : https://prove2.me/theorems/da301c68-7b76-5a81-a3c8-e6e9db0097b0
-- title:
--   P2 M PI Om Loc U Norm One Unit Fixed Points sig R sc  ac17181b60ed: P2 M PI Om Loc U Norm One Unit Fixed Points sig R sc  ac17181b60ed
-- statement:
--   The P2 M PI Om Loc U Norm One Unit Fixed Points sig R sc  ac17181b60ed construction uses the P2 M PI Om Loc U Norm One Unit Fixed Points sig R sc  ac17181b60ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/NormOneUnitFixedPoints.lean#L166-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/NormOneUnitFixedPoints.lean#L166-L167

import Mathlib
import Definitions.hex_e7.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_GramInvOHolds
import Definitions.hex_7b.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SigRAlgebraMap
import Definitions.hex_2e.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_NormLeOfNear
import Definitions.hex_73.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OBas1OfUnitV
import Definitions.hex_fb.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_MemUnifOIff
import Definitions.hex_4b.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_NormOneUnitFixedPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.NormOneUnitFixedPoints
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain
open PI.VolStabSW PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))

theorem P2M_PI_OmLocU_NormOneUnitFixedPoints_sigR_sc__ac17181b60ed (r : Fv F v) : sigR (Fv F v) σ (sc (E := E) v r) = sc (E := E) v r := by sorry

alias «PI».«OmLocU».«NormOneUnitFixedPoints».«sigR_sc'» := P2M_PI_OmLocU_NormOneUnitFixedPoints_sigR_sc__ac17181b60ed
