-- Prove2me | Theorems.hex_ce.hex_6c.Thm_GlobalTheory_VacFactor_eigen_finset
-- name    : GlobalTheory.VacFactor.eigen_finset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:02:41.96496+00:00
-- url     : https://prove2.me/theorems/ce6cfd1e-2115-52c6-8283-971a21d10235
-- title:
--   Vac Factor: eigen finset
-- statement:
--   The Vac Factor construction uses the eigen finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumUniqueProductEigen.lean#L108-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VacuumUniqueProductEigen.lean#L108-L123

import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_29.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFunctionFactorizableSum
import Definitions.hex_f1.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumUniqueProductEigen
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac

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

theorem GlobalTheory.VacFactor.eigen_finset (ψ : AddChar (AF F) ℂ) (vac : ∀ v : Pl F, (κ → Fv F v) → ℂ)
    (Q : ∀ v : Pl F, Set (((κ → Fv F v) × (κ → Fv F v)) × ℂ))
    (hline : ∀ v, ∀ φ ∈ SB (κ → Fv F v), (∀ q ∈ Q v, locOp ψ v q.1 φ = q.2 • φ) → ∃ a : ℂ, φ = a • vac v)
    {g : (κ → Af F) → ℂ} (hg : g ∈ SB (κ → Af F)) (heig : ∀ v, ∀ q ∈ Q v, finOp ψ v q.1 g = q.2 • g)
    (z₀ : ∀ v : Pl F, κ → Fv F v) (y : κ → Af F) (S : Finset (Pl F)) :
    g y * ∏ v ∈ S, vac v (z₀ v) = g (setOn S y z₀) * ∏ v ∈ S, vac v (fun i => evalV F v (y i)) := by sorry
