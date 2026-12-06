-- Prove2me | Theorems.hex_c9.hex_8b.Thm_GlobalTheory_VacLine_RhoSlice_at_dot
-- name    : GlobalTheory.VacLine.RhoSlice.at_dot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:45:30.098556+00:00
-- url     : https://prove2.me/theorems/c98b9984-82c2-5e1d-92e5-ae22cef913be
-- title:
--   Rho Slice: at dot
-- statement:
--   The Rho Slice construction uses the at dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepSliceFiniteOp.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepSliceFiniteOp.lean#L22-L26

import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_f6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepSliceFiniteOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
open GlobalTheory GlobalTheory.VacLine GlobalTheory.VacLine.RhoSlice
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.VacLine.RhoSlice.at_dot {κ : Type} [Fintype κ] {v : Pl F} (a b : κ → AF F) (hb : ∀ i, At (evFin F v) (b i)) :
    At (evFin F v) (a ⬝ᵥ b) := by sorry
