-- Prove2me | Theorems.hex_93.hex_8d.Thm_P2M_GlobalTheory_BSP_Delta_____comm_235efbdc77d6
-- name    : P2M_GlobalTheory_BSP_Delta_____comm_235efbdc77d6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:26:04.186464+00:00
-- url     : https://prove2.me/theorems/938d7a2a-761d-5020-b029-72e5c51e548e
-- title:
--   P2 M Global Theory BSP Delta     comm 235efbdc77d6: P2 M Global Theory BSP Delta     comm 235efbdc77d6
-- statement:
--   The P2 M Global Theory BSP Delta     comm 235efbdc77d6 construction uses the P2 M Global Theory BSP Delta     comm 235efbdc77d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeltaRingStructureDeltaFrobeniusComm.lean#L39-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeltaRingStructureDeltaFrobeniusComm.lean#L39-L61

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_cc.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaRingStructureDeltaFrobeniusComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP

theorem P2M_GlobalTheory_BSP_Delta_____comm_235efbdc77d6 : ∀ (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] (D : Delta l A) (a : A),
    D.δ (D.φ a) = D.φ (D.δ a) := by sorry

alias «GlobalTheory».«BSP».«Delta».«δ_φ_comm» := P2M_GlobalTheory_BSP_Delta_____comm_235efbdc77d6
