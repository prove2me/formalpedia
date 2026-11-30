-- Prove2me | Theorems.hex_7e.hex_0c.Thm_MassDataIdxStImB_map_sup_ker
-- name    : MassDataIdxStImB.map_sup_ker
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:54:18.634123+00:00
-- url     : https://prove2.me/theorems/7e0c08dd-da7b-5277-8557-8e5bda354fd9
-- title:
--   Mass Data Idx St Im B: map sup ker
-- statement:
--   The Mass Data Idx St Im B construction uses the map sup ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ParGMapGlRed.lean#L115-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ParGMapGlRed.lean#L115-L116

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
variable {K Q : Type} [Group K] [Group Q] (ρ : K →* Q) (S' : Subgroup K)

theorem MassDataIdxStImB.map_sup_ker : (S' ⊔ ρ.ker).map ρ = S'.map ρ := by sorry
