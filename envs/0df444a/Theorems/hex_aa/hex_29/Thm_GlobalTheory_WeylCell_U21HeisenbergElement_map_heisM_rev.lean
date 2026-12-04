-- Prove2me | Theorems.hex_aa.hex_29.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_map_heisM_rev
-- name    : GlobalTheory.WeylCell.U21HeisenbergElement.map_heisM_rev
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:49:03.846139+00:00
-- url     : https://prove2.me/theorems/aa29479b-42a0-573f-99ee-f19140f862c0
-- title:
--   U21 Heisenberg Element: map heis M rev
-- statement:
--   The U21 Heisenberg Element construction uses the map heis M rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryThreeRankOneSphericalVectorCellValue.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryThreeRankOneSphericalVectorCellValue.lean#L46-L56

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

theorem GlobalTheory.WeylCell.U21HeisenbergElement.map_heisM_rev (σ : L →+* L) {n : ℕ} {i j k : Fin n} (hr : i.rev = k) (hj : j.rev = j) (p q r : L)
    (s t : Fin n) : σ (heisM i j k p q r t.rev s.rev) = heisM i j k (σ q) (σ p) (σ r) s t := by sorry
