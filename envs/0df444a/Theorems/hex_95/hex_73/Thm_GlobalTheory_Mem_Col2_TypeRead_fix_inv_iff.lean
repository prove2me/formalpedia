-- Prove2me | Theorems.hex_95.hex_73.Thm_GlobalTheory_Mem_Col2_TypeRead_fix_inv_iff
-- name    : GlobalTheory.Mem.Col2.TypeRead.fix_inv_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:51:40.535843+00:00
-- url     : https://prove2.me/theorems/95736d3d-ff8b-5643-a421-b7fa4ada11a1
-- title:
--   Type Read: fix inv iff
-- statement:
--   The Type Read construction uses the fix inv iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIffRead.lean#L114-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIffRead.lean#L114-L122

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianStepLevelOfChartFormsLevel
import Definitions.hex_16.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedTopLevelChain
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepBeforeClNonempty
import Definitions.hex_5a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIffRead
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeRead
variable {K L : Type} [CommRing K] [CommRing L] {n : ℕ}

theorem GlobalTheory.Mem.Col2.TypeRead.fix_inv_iff (M : GL (Fin n) K) (c : Fin n → K) :
    ((M⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ c = c ↔ (M : Matrix (Fin n) (Fin n) K) *ᵥ c = c := by sorry
