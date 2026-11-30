-- Prove2me | Theorems.hex_b3.hex_af.Thm_PIW_MassDataColumns_col_unit_iff
-- name    : PIW.MassDataColumns.col_unit_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:06:37.773147+00:00
-- url     : https://prove2.me/theorems/b3af742d-f472-5cf0-9137-932c30c51f53
-- title:
--   Mass Data Columns: col unit iff
-- statement:
--   The Mass Data Columns construction uses the col unit iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/HFrame.lean#L110-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/HFrame.lean#L110-L117

import Definitions.hex_f7.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HBlock
import Definitions.hex_d0.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Matrix Formalism.FourierDecayAlt.S3
variable {A : Type} [CommRing A] {r k : ℕ}
variable {K : Type} [Field K] {r k : ℕ}

theorem PIW.MassDataColumns.col_unit_iff (M : Matrix (Idx r k) (Idx r k) K) (s : Idx r k) :
    M *ᵥ Pi.single s 1 = Pi.single s 1 ↔ ∀ t, M t s = (1 : Matrix (Idx r k) (Idx r k) K) t s := by sorry
