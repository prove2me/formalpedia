-- Prove2me | Theorems.hex_6d.hex_48.Thm_P2M_GlobalTheory_WeylCell_U21HeisenbergElement_ordL_one__5d0807c4dce1
-- name    : P2M_GlobalTheory_WeylCell_U21HeisenbergElement_ordL_one__5d0807c4dce1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:50:06.777467+00:00
-- url     : https://prove2.me/theorems/6d48cf5c-bff4-596a-8754-031e8391316c
-- title:
--   P2 M Global Theory Weyl Cell U21 Heisenberg Element ord L one  5d0807c4dce1: P2 M Global Theory Weyl Cell U21 Heisenberg Element ord L one  5d0807c4dce1
-- statement:
--   The P2 M Global Theory Weyl Cell U21 Heisenberg Element ord L one  5d0807c4dce1 construction uses the P2 M Global Theory Weyl Cell U21 Heisenberg Element ord L one  5d0807c4dce1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryThreeRankOneSphericalVectorCellValue.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryThreeRankOneSphericalVectorCellValue.lean#L120-L121

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_b9.hex_85.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawa
import Definitions.hex_88.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryThreeRankOneSphericalVectorCellValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
open GlobalTheory GlobalTheory.WeylCell GlobalTheory.WeylCell.U21HeisenbergElement
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]

theorem P2M_GlobalTheory_WeylCell_U21HeisenbergElement_ordL_one__5d0807c4dce1 : ordL (1 : L) = 0 := by sorry

alias «GlobalTheory».«WeylCell».«U21HeisenbergElement».«ordL_one'» := P2M_GlobalTheory_WeylCell_U21HeisenbergElement_ordL_one__5d0807c4dce1
