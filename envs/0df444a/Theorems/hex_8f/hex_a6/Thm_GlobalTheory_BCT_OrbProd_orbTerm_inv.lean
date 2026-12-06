-- Prove2me | Theorems.hex_8f.hex_a6.Thm_GlobalTheory_BCT_OrbProd_orbTerm_inv
-- name    : GlobalTheory.BCT.OrbProd.orbTerm_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:46:47.183775+00:00
-- url     : https://prove2.me/theorems/8fa65221-b50d-5b20-9ff0-d6a816672741
-- title:
--   Orb Prod: orb Term inv
-- statement:
--   The Orb Prod construction uses the orb Term inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralProductGroup.lean#L212-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalIntegralProductGroup.lean#L212-L225

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_b0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageLinearTranslateConstStatement
import Definitions.hex_08.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageProdMulEqMulStatement
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.OrbProd
variable {G : Type} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem GlobalTheory.BCT.OrbProd.orbTerm_inv (θ : G →* G) (K : Subgroup G) (δ : G) (f : G → ℂ)
    (hf : ∀ x : G, (rStab fun k : K => f ((x * k)⁻¹ * δ * θ (x * k))).index ≠ 0)
    {t k : G} (ht : t ∈ twCent θ δ) (hk : k ∈ K) (x : G) :
    orbTerm θ K δ f (t * x * k) = orbTerm θ K δ f x := by sorry
