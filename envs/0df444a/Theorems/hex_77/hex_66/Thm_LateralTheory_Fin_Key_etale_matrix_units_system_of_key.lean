-- Prove2me | Theorems.hex_77.hex_66.Thm_LateralTheory_Fin_Key_etale_matrix_units_system_of_key
-- name    : LateralTheory.Fin.Key.etale_matrix_units_system_of_key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:34:07.40912+00:00
-- url     : https://prove2.me/theorems/77663ed8-d61e-51aa-81f8-8a40f164f4f7
-- title:
--   Key: etale matrix units system of key
-- statement:
--   The Key construction uses the etale matrix units system of key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinKey.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinKey.lean#L19-L20

import Definitions.hex_25.hex_40.Def_Development_EtaleCohomology_DivisorCycles_MatUnitsOf
import Definitions.hex_05.hex_77.Def_Development_EtaleCohomology_DivisorCycles_ConjugateIdempotents
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
import Definitions.hex_43.hex_ec.Def_Development_EtaleCohomology_DivisorCycles_ZclMulPf
import Definitions.hex_31.hex_37.Def_Development_EtaleCohomology_DivisorCycles_TangentIndexDvd
import Definitions.hex_13.hex_10.Def_Development_EtaleCohomology_DivisorCycles_TangentFieldExtension
import Definitions.hex_ea.hex_e2.Def_Development_EtaleCohomology_DivisorCycles_ExpVanPf
import Definitions.hex_10.hex_56.Def_Development_EtaleCohomology_DivisorCycles_UnipotentPartTrivial
import Definitions.hex_ab.hex_d1.Def_Development_EtaleCohomology_DivisorCycles_GenSpecProof
import Definitions.hex_68.hex_4e.Def_Development_EtaleCohomology_DivisorCycles_SpecPtPf
import Definitions.hex_19.hex_46.Def_Development_EtaleCohomology_DivisorCycles_TorusPtPf
import Definitions.hex_20.hex_98.Def_Development_EtaleCohomology_DivisorCycles_DegPoly2
import Definitions.hex_0c.hex_5f.Def_Development_EtaleCohomology_DivisorCycles_TangentDegree
import Definitions.hex_ed.hex_b1.Def_Development_EtaleCohomology_DivisorCycles_CycleCount2
import Definitions.hex_1e.hex_df.Def_Development_EtaleCohomology_DivisorCycles_SumMulSum
import Definitions.hex_49.hex_30.Def_Development_EtaleCohomology_DivisorCycles_FinKey
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.Key

theorem LateralTheory.Fin.Key.etale_matrix_units_system_of_key : LateralTheory.DivDb.MatrixUnits₂ := by sorry
