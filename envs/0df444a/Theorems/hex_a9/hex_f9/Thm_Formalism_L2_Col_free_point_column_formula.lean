-- Prove2me | Theorems.hex_a9.hex_f9.Thm_Formalism_L2_Col_free_point_column_formula
-- name    : Formalism.L2.Col.free_point_column_formula
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:32:45.520893+00:00
-- url     : https://prove2.me/theorems/a9f9eab5-6369-5a9a-84ae-c122c6820d3c
-- title:
--   Col: free point column formula
-- statement:
--   The Col construction uses the free point column formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L128-L131

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base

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

theorem Formalism.L2.Col.free_point_column_formula (y : HomE E n' n) (t : Loc.FC n' (c + 1) n c → E) (l : Fin (n + c)) (s : Fin (n' + (c + 1))) :
    Loc.xx1 y t (Pi.single s 1) l =
      if hf : Loc.IsFree n' n c l.1 s.1 then t ⟨(l, s), hf⟩ else PI.UnfoldEquiv.UnitaryGroupMassFormula.base y l s := by sorry
