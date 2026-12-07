-- Prove2me | Theorems.hex_65.hex_6b.Thm_P2M_GlobalTheory_BSP_LSq___natCast_47b2984c271a
-- name    : P2M_GlobalTheory_BSP_LSq___natCast_47b2984c271a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:27:29.7174+00:00
-- url     : https://prove2.me/theorems/656bd1ac-f943-5bb3-a970-0b414c0284cf
-- title:
--   P2 M Global Theory BSP LSq   nat Cast 47b2984c271a: P2 M Global Theory BSP LSq   nat Cast 47b2984c271a
-- statement:
--   The P2 M Global Theory BSP LSq   nat Cast 47b2984c271a construction uses the P2 M Global Theory BSP LSq   nat Cast 47b2984c271a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimeNotMemSqAndDeltaNotMem.lean#L18-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimeNotMemSqAndDeltaNotMem.lean#L18-L44

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_8d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimeNotMemSqAndDeltaNotMem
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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.LSq

theorem P2M_GlobalTheory_BSP_LSq___natCast_47b2984c271a (l : ℕ) [hl : Fact l.Prime] {A : Type} [CommRing A] (D : Delta l A) (n : ℕ) :
    D.δ (n : A) = ((cInt l n : ℤ) : A) := by sorry

alias «GlobalTheory».«BSP».«LSq».«δ_natCast» := P2M_GlobalTheory_BSP_LSq___natCast_47b2984c271a
