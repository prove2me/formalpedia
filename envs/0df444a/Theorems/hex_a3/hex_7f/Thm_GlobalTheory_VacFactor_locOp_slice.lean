-- Prove2me | Theorems.hex_a3.hex_7f.Thm_GlobalTheory_VacFactor_locOp_slice
-- name    : GlobalTheory.VacFactor.locOp_slice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:59:40.004182+00:00
-- url     : https://prove2.me/theorems/a37f4aec-c658-59ca-b8e3-646c9c6fd3d4
-- title:
--   Vac Factor: loc Op slice
-- statement:
--   The Vac Factor construction uses the loc Op slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumUniqueProductEigen.lean#L86-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumUniqueProductEigen.lean#L86-L94

import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_29.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFunctionFactorizableSum
import Definitions.hex_f1.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumUniqueProductEigen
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
open scoped Classical
open GlobalTheory GlobalTheory.VacFactor
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.VacFactor.locOp_slice (ψ : AddChar (AF F) ℂ) (g : (κ → Af F) → ℂ) (y : κ → Af F) (v : Pl F)
    (p : (κ → Fv F v) × (κ → Fv F v)) (c : ℂ) (h : finOp ψ v p g = c • g) :
    locOp ψ v p (fun z => g (setAt y v z)) = c • fun z => g (setAt y v z) := by sorry
