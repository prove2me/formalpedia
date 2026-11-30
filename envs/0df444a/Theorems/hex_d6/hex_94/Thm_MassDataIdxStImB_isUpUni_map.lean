-- Prove2me | Theorems.hex_d6.hex_94.Thm_MassDataIdxStImB_isUpUni_map
-- name    : MassDataIdxStImB.isUpUni_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:55:06.405087+00:00
-- url     : https://prove2.me/theorems/d6941f2c-e2e3-54db-abc1-82a0705ac89f
-- title:
--   Mass Data Idx St Im B: is Up Uni map
-- statement:
--   The Mass Data Idx St Im B construction uses the is Up Uni map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ParGMapGlRed.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ParGMapGlRed.lean#L42-L47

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
variable {A B : Type} [CommRing A] [CommRing B] {r k : ℕ}

theorem MassDataIdxStImB.isUpUni_map (f : A → B) (h0 : f 0 = 0) (h1 : f 1 = 1) {n : ℕ} {h : Matrix (Fin n) (Fin n) A}
    (hh : IsUpUni h) : IsUpUni (h.map f) := by sorry
