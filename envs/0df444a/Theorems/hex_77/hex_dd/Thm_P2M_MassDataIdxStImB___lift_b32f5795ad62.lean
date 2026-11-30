-- Prove2me | Theorems.hex_77.hex_dd.Thm_P2M_MassDataIdxStImB___lift_b32f5795ad62
-- name    : P2M_MassDataIdxStImB___lift_b32f5795ad62
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:37:42.634264+00:00
-- url     : https://prove2.me/theorems/77dd4aef-d960-5342-ad41-801bcbe42d59
-- title:
--   P2 M Mass Data Idx St Im B   lift b32f5795ad62: P2 M Mass Data Idx St Im B   lift b32f5795ad62
-- statement:
--   The P2 M Mass Data Idx St Im B   lift b32f5795ad62 construction uses the P2 M Mass Data Idx St Im B   lift b32f5795ad62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ParGMapGlRed.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ParGMapGlRed.lean#L25-L30

import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
import Definitions.hex_11.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GlRedEqOneIff
import Definitions.hex_d5.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParGMapGlRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStImB
open Matrix Formalism.FourierDecayAlt.S3 MassDataIdxStIm MassDataIdxRed
open Formalism.DoubleCosetMeasures (IsUpUni)
variable {R S : Type} [CommRing R] [CommRing S] (π : R →+* S) (hπ : Function.Surjective π)

theorem P2M_MassDataIdxStImB___lift_b32f5795ad62 (s : S) : π (lift π hπ s) = s := by sorry

alias «MassDataIdxStImB».«π_lift» := P2M_MassDataIdxStImB___lift_b32f5795ad62
