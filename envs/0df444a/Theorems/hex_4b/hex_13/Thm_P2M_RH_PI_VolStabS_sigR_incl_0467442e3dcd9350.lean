-- Prove2me | Theorems.hex_4b.hex_13.Thm_P2M_RH_PI_VolStabS_sigR_incl_0467442e3dcd9350
-- name    : P2M_RH_PI_VolStabS_sigR_incl_0467442e3dcd9350
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:36:18.514637+00:00
-- url     : https://prove2.me/theorems/4b139f7a-c76f-5fb0-872e-6a888e6a1eac
-- title:
--   P2 M RH PI Vol Stab S sig R incl 0467442e3dcd9350: P2 M RH PI Vol Stab S sig R incl 0467442e3dcd9350
-- statement:
--   The P2 M RH PI Vol Stab S sig R incl 0467442e3dcd9350 construction uses the P2 M RH PI Vol Stab S sig R incl 0467442e3dcd9350 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensCnt.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensCnt.lean#L19-L22

import Mathlib
import Definitions.hex_00.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensCntL
import Definitions.hex_a2.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensCntD
import Definitions.hex_44.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensCntQ
import Definitions.hex_1f.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHL
import Definitions.hex_61.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensCnt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) {σ : E →ₐ[F] E} (A : AntiB F E σ)

theorem P2M_RH_PI_VolStabS_sigR_incl_0467442e3dcd9350 (e : E) : sigR (Fv F v) σ (inclR (Fv F v) e) = inclR (Fv F v) (σ e) := by sorry

alias «PI».«VolStabS».«sigR_incl» := P2M_RH_PI_VolStabS_sigR_incl_0467442e3dcd9350
