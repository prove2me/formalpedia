-- Prove2me | Theorems.hex_81.hex_08.Thm_GlobalTheory_HWL_Back_layers_of_exists
-- name    : GlobalTheory.HWL.Back.layers_of_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:10:55.672827+00:00
-- url     : https://prove2.me/theorems/8108cb09-595c-5cd0-b25d-30ee03feaa4c
-- title:
--   Back: layers of exists
-- statement:
--   The Back construction uses the layers of exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LayersOfExists.lean#L269-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LayersOfExists.lean#L269-L294

import Mathlib
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysLatOfTrivial
import Definitions.hex_10.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LayersOfExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Back
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
open scoped Classical
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 2000000

theorem GlobalTheory.HWL.Back.layers_of_exists (P : LocPrime l) (AI : LocAinf l P) (H : LocHW l P) (F : LocFon l P AI H)
    (C : LocCmpT l P AI H F) (K : FinExt l) (s : ℕ) (LL : FinExt l) (g : Good K s LL) :
    Nonempty (Layers P AI K s LL) := by sorry
