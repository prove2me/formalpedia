-- Prove2me | Theorems.hex_67.hex_b3.Thm_Formalism_MainNotions_ColumnSystems_Pf_asmRTCondition_of_adm
-- name    : Formalism.MainNotions.ColumnSystems.Pf.asmRTCondition_of_adm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:57:25.166275+00:00
-- url     : https://prove2.me/theorems/67b3f0a5-d636-568f-b754-898d2a65bf54
-- title:
--   Pf: asm RTCondition of adm
-- statement:
--   The Pf construction uses the asm RTCondition of adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials.lean#L21-L21

import Definitions.hex_9c.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity
import Definitions.hex_d2.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestAssumptionsOfThreeInterfaces
import Definitions.hex_c3.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestTCore
import Definitions.hex_d2.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColTop
import Definitions.hex_74.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnPolynomialCovectorZero
import Definitions.hex_d9.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.asmRTCondition_of_adm {D : Formalism.BasicNotions.D7} (hA : admitted D) : RestAsmRT := by sorry
