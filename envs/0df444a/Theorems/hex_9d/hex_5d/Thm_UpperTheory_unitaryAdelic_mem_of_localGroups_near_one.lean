-- Prove2me | Theorems.hex_9d.hex_5d.Thm_UpperTheory_unitaryAdelic_mem_of_localGroups_near_one
-- name    : UpperTheory.unitaryAdelic_mem_of_localGroups_near_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:48:38.904015+00:00
-- url     : https://prove2.me/theorems/9d5dfabf-9582-5488-bd51-5ee32c5dc9f3
-- title:
--   Upper Theory: unitary Adelic mem of local Groups near one
-- statement:
--   The Upper Theory construction uses the unitary Adelic mem of local Groups near one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/UnitaryAdelicMemOfLocalGroupsNearOne.lean#L20-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/UnitaryAdelicMemOfLocalGroupsNearOne.lean#L20-L44

import Definitions.hex_16.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SchurStep
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Definitions.hex_ac.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BadFactor
import Definitions.hex_96.hex_eb.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CommuteTheta
import Definitions.hex_35.hex_8b.Def_Development_AutomorphicArithmetic_AdelicQuotients_UnitaryAdelicMemOfLocalGroupsNearOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.PRep Formalism.BasicNotions UpperTheory.TP

theorem UpperTheory.unitaryAdelic_mem_of_localGroups_near_one :
    ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {X : Spc F E n} (S : Finset (Pl F)) (H : Pl F → Subgroup (UA σ X.J)), (∀ v ∈ S, ∃ O : Set (UA σ X.J), IsOpen O ∧ 1 ∈ O ∧ ∀ g ∈ locGrp σ X v, g ∈ O → g ∈ H v) → (∀ b ∈ gAt σ X S, ∃ c : Pl F → UA σ X.J, (∀ v, c v ∈ locGrp σ X v) ∧ (∀ v ∈ S, OffAt v ((c v)⁻¹ * b)) ∧ ∀ H : Subgroup (UA σ X.J), (∀ v ∈ S, c v ∈ H) → b ∈ H) → IsOpen {b : gAt σ X S | b.1 ∈ ⨆ v ∈ S, H v} := by sorry
