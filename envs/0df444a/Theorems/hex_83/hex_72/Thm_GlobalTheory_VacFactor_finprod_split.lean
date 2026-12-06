-- Prove2me | Theorems.hex_83.hex_72.Thm_GlobalTheory_VacFactor_finprod_split
-- name    : GlobalTheory.VacFactor.finprod_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:02:10.979276+00:00
-- url     : https://prove2.me/theorems/83729b0c-61ed-54ce-a9bb-7cd5a3e03380
-- title:
--   Vac Factor: finprod split
-- statement:
--   The Vac Factor construction uses the finprod split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumUniqueProductEigen.lean#L125-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumUniqueProductEigen.lean#L125-L146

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

theorem GlobalTheory.VacFactor.finprod_split (S : Finset (Pl F)) (y : κ → Af F) (A : Pl F → ℂ) :
    (∏ᶠ u, if u ∈ S then A u else indO u (fun i => evalV F u (y i))) =
      (∏ u ∈ S, A u) * ∏ᶠ u, if u ∈ S then (1 : ℂ) else indO u (fun i => evalV F u (y i)) := by sorry
