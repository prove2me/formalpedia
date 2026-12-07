-- Prove2me | Theorems.hex_7d.hex_6b.Thm_GlobalTheory_ConeSchwartz_mem_schA_of_level_gen
-- name    : GlobalTheory.ConeSchwartz.mem_schA_of_level_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:37:01.371247+00:00
-- url     : https://prove2.me/theorems/7d6b590c-b803-5967-b763-80ca0320f4ae
-- title:
--   Cone Schwartz: mem sch A of level gen
-- statement:
--   The Cone Schwartz construction uses the mem sch A of level gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationStabiliserMeasure.lean#L43-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationStabiliserMeasure.lean#L43-L82

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicSchwartzSpaceOfLevelCompactSchwartz
import Definitions.hex_bb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenStabilizerTriplesStatement
import Definitions.hex_31.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenStabilizerIntegralStatement
import Definitions.hex_bf.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarEigenUnfoldingStatement
import Definitions.hex_30.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationStabiliserMeasure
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeSchwartz
open GlobalTheory.ThetaTransform
open scoped Classical

theorem GlobalTheory.ConeSchwartz.mem_schA_of_level_gen (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (Φ : (κ → AF F) → ℂ)
    (hU : ∃ U : AddSubgroup (κ → AF F), IsOpen (U : Set (κ → AF F)) ∧ ∀ u ∈ U, (∀ i, (u i).1 = 0) → ∀ x, Φ (x + u) = Φ x)
    (hC : ∃ C : Set (κ → FiniteAdeleRing (𝓞 F) F), IsCompact C ∧ ∀ x, Φ x ≠ 0 → (fun i => (x i).2) ∈ C)
    (hS : ∀ x, ∃ g : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ, ∀ t, g t = Φ (x + embR t)) :
    Φ ∈ schA F κ := by sorry
