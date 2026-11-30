-- Prove2me | Theorems.hex_8d.hex_02.Thm_Formalism_EigenvalueLevelCeiling_errSumGood
-- name    : Formalism.EigenvalueLevelCeiling.errSumGood
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:32:12.791449+00:00
-- url     : https://prove2.me/theorems/8d02f515-45ff-4e98-a6a9-2b1a6f3fa70e
-- title:
--   Eigenvalue Level Ceiling: err Sum Good
-- statement:
--   The Eigenvalue Level Ceiling construction uses the err Sum Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MirabolicMackeyTheory/MirabolicIsMackey.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MirabolicMackeyTheory/MirabolicIsMackey.lean#L50-L54

import Definitions.hex_6b.hex_b5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ErrSum
import Definitions.hex_0c.hex_b5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxFull
import Definitions.hex_94.hex_fe.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxPsiGood
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_1b.hex_32.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_LemmaGG
import Definitions.hex_ae.hex_eb.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_Mirabolic
import Definitions.hex_91.hex_8e.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_UnipotentNumeric
import Definitions.hex_85.hex_e6.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_OnExport
import Definitions.hex_23.hex_2c.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_OnLocal
import Definitions.hex_70.hex_92.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_OrthogonalityOfMackey
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_e0.hex_1a.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_AbsorbLocalConditions
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_29.hex_6e.Def_Formalism_MirabolicMackeyTheory_MirabolicIsMackey
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.EigenvalueLevelCeiling

theorem Formalism.EigenvalueLevelCeiling.errSumGood : ErrSumGood := by sorry
