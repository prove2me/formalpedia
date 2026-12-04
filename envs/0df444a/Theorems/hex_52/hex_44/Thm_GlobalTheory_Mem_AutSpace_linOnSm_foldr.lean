-- Prove2me | Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_AutSpace_linOnSm_foldr
-- name    : GlobalTheory.Mem.AutSpace.linOnSm_foldr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:53:44.492787+00:00
-- url     : https://prove2.me/theorems/52444f40-8537-5f62-9d9b-c720544fcbe1
-- title:
--   Aut Space: lin On Sm foldr
-- statement:
--   The Aut Space construction uses the lin On Sm foldr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DifferentiableOneP.lean#L90-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DifferentiableOneP.lean#L90-L101

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AutSpace
variable {D : D7} (θ : InfF D) (V : HSp D)
variable {θ V}

theorem GlobalTheory.Mem.AutSpace.linOnSm_foldr {α : Type} (T : α → (GA D V → ℂ) → (GA D V → ℂ)) (l : List α)
    (hl : ∀ a ∈ l, LinOnSm θ V (T a)) : LinOnSm θ V fun φ => l.foldr (fun a f => T a f) φ := by sorry
