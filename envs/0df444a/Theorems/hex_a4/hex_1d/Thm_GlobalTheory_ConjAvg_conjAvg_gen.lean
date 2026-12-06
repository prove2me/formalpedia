-- Prove2me | Theorems.hex_a4.hex_1d.Thm_GlobalTheory_ConjAvg_conjAvg_gen
-- name    : GlobalTheory.ConjAvg.conjAvg_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:13:44.805727+00:00
-- url     : https://prove2.me/theorems/a41d9d15-9def-5d44-a0cd-bd0099b663ac
-- title:
--   Conj Avg: conj Avg gen
-- statement:
--   The Conj Avg construction uses the conj Avg gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOfNotFinite.lean#L205-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceOfNotFinite.lean#L205-L279

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_1f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpMemFixed
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_38.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfNotFinite
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ConjAvg
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.ConjAvg.conjAvg_gen (K : Subgroup G) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (ρ : Representation ℂ G V) (K' : Subgroup G) (hK'o : IsOpen (K' : Set G)) (hle : K' ≤ K)
    (hn : (K'.subgroupOf K).Normal) (f : G → ℂ) (hf : IsHecke K' f) :
    IsHecke K' (fun g => avg fun k : K => f ((k : G)⁻¹ * g * k)) ∧
    (∀ k ∈ K, ∀ g, (fun g => avg fun k : K => f ((k : G)⁻¹ * g * k)) (k⁻¹ * g * k) =
      (fun g => avg fun k : K => f ((k : G)⁻¹ * g * k)) g) ∧
    (∀ g, avg (fun k : K => (fun g => avg fun k : K => f ((k : G)⁻¹ * g * k)) ((k : G)⁻¹ * g * k)) =
      (fun g => avg fun k : K => f ((k : G)⁻¹ * g * k)) g) ∧
    twTr ρ K K' (fun g => avg fun k : K => f ((k : G)⁻¹ * g * k)) LinearMap.id = twTr ρ K K' f LinearMap.id := by sorry
