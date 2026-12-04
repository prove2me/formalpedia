-- Prove2me | Theorems.hex_d7.hex_b7.Thm_Formalism_L2_Col_free_point_later_column
-- name    : Formalism.L2.Col.free_point_later_column
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:31:12.111718+00:00
-- url     : https://prove2.me/theorems/d7b76315-8377-5cd9-94a4-acac2fa762b9
-- title:
--   Col: free point later column
-- statement:
--   The Col construction uses the free point later column property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L165-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L165-L178

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n' n c : ℕ}

theorem Formalism.L2.Col.free_point_later_column (y : HomE E n' n) (t : Loc.FC n' (c + 1) n c → E) (l : Fin (n + c)) (s' : Fin (n' + (c + 1))) (hl : n ≤ l.1)
    (hs : s'.1 ≤ n' + (l.1 - n)) : Loc.xx1 y t (Pi.single s' 1) l = if s'.1 = n' + (l.1 - n) then 1 else 0 := by sorry
