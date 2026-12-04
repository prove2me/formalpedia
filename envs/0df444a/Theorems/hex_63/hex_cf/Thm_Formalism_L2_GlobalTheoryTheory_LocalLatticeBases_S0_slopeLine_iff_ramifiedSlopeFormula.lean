-- Prove2me | Theorems.hex_63.hex_cf.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_slopeLine_iff_ramifiedSlopeFormula
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.slopeLine_iff_ramifiedSlopeFormula
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:58:56.387485+00:00
-- url     : https://prove2.me/theorems/63cf0165-0861-5143-ba20-98338546b390
-- title:
--   S0: slope Line iff ramified Slope Formula
-- statement:
--   The S0 construction uses the slope Line iff ramified Slope Formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeLineRamifiedFormula.lean#L47-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeLineRamifiedFormula.lean#L47-L47

import Definitions.hex_da.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeFormulaOfCharacterFinite
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_c6.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_AdmissibleStabilisersOfCompatibleForms
import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_aa.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeLineRamifiedFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms Classical
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.slopeLine_iff_ramifiedSlopeFormula : Formalism.MainNotions.product_first_zeroth_parts.SlopeLine D u ↔ RamifiedSlopeFormula D u := by sorry
