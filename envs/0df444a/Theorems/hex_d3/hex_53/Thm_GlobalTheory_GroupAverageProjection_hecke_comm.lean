-- Prove2me | Theorems.hex_d3.hex_53.Thm_GlobalTheory_GroupAverageProjection_hecke_comm
-- name    : GlobalTheory.GroupAverageProjection.hecke_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:43:59.988241+00:00
-- url     : https://prove2.me/theorems/d35345ac-2cca-5837-b1d8-4946191dd4a0
-- title:
--   Group Average Projection: hecke comm
-- statement:
--   The Group Average Projection construction uses the hecke comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqTopOfStable.lean#L124-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqTopOfStable.lean#L124-L198

import Mathlib
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFactorisationCuspidal
import Definitions.hex_fa.hex_40.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FlathTensorProduct
import Definitions.hex_96.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnitaryIrreducibleAdmissible
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_ec.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqTopOfStable
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GroupAverageProjection
open GlobalTheory.PRep
variable {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.GroupAverageProjection.hecke_comm (K : Subgroup G) (θ : G → G) (hmul : ∀ x y, θ (x * y) = θ y * θ x) (hinv : ∀ x, θ (θ x) = x)
    (hdc : ∀ g, ∃ a ∈ K, ∃ b ∈ K, θ g = a * g * b) (ρ : Representation ℂ G W)
    (hτ : ∀ v, ∃ N : Subgroup K, N.Normal ∧ N.FiniteIndex ∧ ∀ n ∈ N, ρ (n : K) v = v)
    (e : W →ₗ[ℂ] W) (he : ∀ (k : K) v, e (ρ k v) = e v)
    (hm : ∀ (N : Subgroup K) [Fintype (K ⧸ N)] (v : W), (∀ n ∈ N, ρ (n : K) v = v) →
      e v = mean (ρ.comp K.subtype) N v)
    (v : W) (hv : ∀ k : K, ρ k v = v) (g h : G) : e (ρ g (e (ρ h v))) = e (ρ h (e (ρ g v))) := by sorry
