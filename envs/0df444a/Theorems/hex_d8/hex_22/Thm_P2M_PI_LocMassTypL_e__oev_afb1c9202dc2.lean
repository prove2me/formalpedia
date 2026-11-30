-- Prove2me | Theorems.hex_d8.hex_22.Thm_P2M_PI_LocMassTypL_e__oev_afb1c9202dc2
-- name    : P2M_PI_LocMassTypL_e__oev_afb1c9202dc2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:40:01.725241+00:00
-- url     : https://prove2.me/theorems/d822a519-5c50-50e9-be94-e04dfc93293e
-- title:
--   P2 M PI Loc Mass Typ L e  oev afb1c9202dc2: P2 M PI Loc Mass Typ L e  oev afb1c9202dc2
-- statement:
--   The P2 M PI Loc Mass Typ L e  oev afb1c9202dc2 construction uses the P2 M PI Loc Mass Typ L e  oev afb1c9202dc2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/MemSecondProjectionIff.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalMassType/MemSecondProjectionIff.lean#L45-L47

import Definitions.hex_9d.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_WProof
import Definitions.hex_36.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_LatBasis
import Definitions.hex_e9.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_MemSecondProjectionIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypL
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix
  PI.LocMassTypW
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)} (D : SD σ v) {n : ℕ}

theorem P2M_PI_LocMassTypL_e__oev_afb1c9202dc2 : 1 - D.e ∈ OEv (E := E) v := by sorry

alias «PI».«LocMassTypL».«e'_oev» := P2M_PI_LocMassTypL_e__oev_afb1c9202dc2
