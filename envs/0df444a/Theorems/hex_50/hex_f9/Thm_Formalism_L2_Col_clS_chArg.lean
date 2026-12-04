-- Prove2me | Theorems.hex_50.hex_f9.Thm_Formalism_L2_Col_clS_chArg
-- name    : Formalism.L2.Col.clS_chArg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:27:36.23859+00:00
-- url     : https://prove2.me/theorems/50f9a1ab-ad9f-5dbc-aaf5-4031c47caa8b
-- title:
--   Col: cl S ch Arg
-- statement:
--   The Col construction uses the cl S ch Arg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L214-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L214-L240

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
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

theorem Formalism.L2.Col.clS_chArg {r : Sp E (n' + (c + 1)) ≃ₗ[E] Sp E (n' + (c + 1))} (hr : Loc.R1cond E n' (c + 1) r) (y : HomE E n' n)
    (t : Loc.FC n' (c + 1) n c → E) :
    Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 y t ∘ₗ r.toLinearMap) =
      Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 y t) + Loc.n1Arg r := by sorry
