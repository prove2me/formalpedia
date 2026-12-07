-- Prove2me | Theorems.hex_86.hex_bc.Thm_GlobalTheory_PureML_finprod_eq_mul
-- name    : GlobalTheory.PureML.finprod_eq_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:14:01.118637+00:00
-- url     : https://prove2.me/theorems/86bc8e67-be58-5e54-b82e-141bca9bc1a4
-- title:
--   Pure ML: finprod eq mul
-- statement:
--   The Pure ML construction uses the finprod eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMultilinearFactorization.lean#L18-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMultilinearFactorization.lean#L18-L44

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_0d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMultilinearFactorization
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
open GlobalTheory GlobalTheory.PureML
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.PureML.finprod_eq_mul {κ : Type} [Finite κ] (vac : ∀ v : Pl F, (κ → Fv F v) → ℂ)
    (hstd : ∀ᶠ v in Filter.cofinite, vac v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1)
    (T : Finset (Pl F)) (x : κ → AF F) :
    ∃ c : ℂ, ∀ (φ : ∀ v : T, (κ → Fv F v) → ℂ) (g : ∀ v : Pl F, (κ → Fv F v) → ℂ),
      (∀ v (h : v ∈ T), g v = φ ⟨v, h⟩) → (∀ v ∉ T, g v = vac v) →
      (∏ᶠ v, g v fun i => evFin F v (x i)) = c * ∏ v : T, φ v fun i => evFin F v.1 (x i) := by sorry
