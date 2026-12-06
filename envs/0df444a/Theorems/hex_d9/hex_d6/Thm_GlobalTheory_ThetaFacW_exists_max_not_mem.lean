-- Prove2me | Theorems.hex_d9.hex_d6.Thm_GlobalTheory_ThetaFacW_exists_max_not_mem
-- name    : GlobalTheory.ThetaFacW.exists_max_not_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:59:27.375047+00:00
-- url     : https://prove2.me/theorems/d9d6e914-5150-53c5-baf7-0c7bc7991b82
-- title:
--   Theta Fac W: exists max not mem
-- statement:
--   The Theta Fac W construction uses the exists max not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaxNotMem.lean#L12-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaxNotMem.lean#L12-L45

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_8d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaFacW
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaFac

theorem GlobalTheory.ThetaFacW.exists_max_not_mem {T : Type*} [AddCommGroup T] [Module ℂ T] (St : Submodule ℂ T → Prop) (D K : Submodule ℂ T)
    (hK : St K) (hKD : K ≤ D)
    (hchain : ∀ c : Set (Submodule ℂ T), c.Nonempty → IsChain (· ≤ ·) c → (∀ N ∈ c, St N) → St (sSup c))
    (hsup : ∀ N₁ N₂, St N₁ → St N₂ → N₁ ≤ D → N₂ ≤ D → St (N₁ ⊔ N₂))
    (hcompl : ∀ N, St N → K ≤ N → N ≤ D → ∃ C, St C ∧ C ≤ D ∧ N ⊔ C = D ∧ N ⊓ C = K)
    (x : T) (hxD : x ∈ D) (hxK : x ∉ K) :
    ∃ N, St N ∧ K ≤ N ∧ N ≤ D ∧ x ∉ N ∧ ∀ N', N ≤ N' → N' ≤ D → St N' → N' = N ∨ N' = D := by sorry
