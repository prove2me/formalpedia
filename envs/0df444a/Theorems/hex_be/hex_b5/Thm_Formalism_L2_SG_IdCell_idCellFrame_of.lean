-- Prove2me | Theorems.hex_be.hex_b5.Thm_Formalism_L2_SG_IdCell_idCellFrame_of
-- name    : Formalism.L2.SG.IdCell.idCellFrame_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:02:10.453653+00:00
-- url     : https://prove2.me/theorems/beb53d43-5f51-4d44-9008-6fdb5952c077
-- title:
--   Id Cell: id Cell Frame of
-- statement:
--   The Id Cell construction uses the id Cell Frame of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/IdCell.lean#L45-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/IdCell.lean#L45-L55

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.IdCell
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S

theorem Formalism.L2.SG.IdCell.idCellFrame_of {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] [Algebra K E]
    (hR : RelevScalar E K) (hN : NormRoot E) (hM : RootModP E) : IdCellFrame E K := by sorry
