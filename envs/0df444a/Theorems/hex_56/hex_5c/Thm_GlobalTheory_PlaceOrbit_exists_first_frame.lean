-- Prove2me | Theorems.hex_56.hex_5c.Thm_GlobalTheory_PlaceOrbit_exists_first_frame
-- name    : GlobalTheory.PlaceOrbit.exists_first_frame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:54:07.373017+00:00
-- url     : https://prove2.me/theorems/565c5843-fcc5-5979-8d44-afcde63f4b27
-- title:
--   Place Orbit: exists first frame
-- statement:
--   The Place Orbit construction uses the exists first frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCompletionEquiv.lean#L121-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCompletionEquiv.lean#L121-L149

import Mathlib
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
import Definitions.hex_03.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteAndCardQuotientAdicCompletionInteg
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLift
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemDualSetOfMemSpan
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
import Definitions.hex_26.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompletionEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.GO.PlWitt
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaceOrbit
variable {F : Type} [Field F] [NumberField F] {p n : ℕ} [hp : Fact p.Prime]

theorem GlobalTheory.PlaceOrbit.exists_first_frame {E : Type} [Field E] [NumberField E] [Algebra F E] {k : ℕ} (w : HeightOneSpectrum (𝓞 F))
    (φ : E ⊗[F] w.adicCompletion F ≃+* w.adicCompletion F × w.adicCompletion F)
    (halg : ∀ a : w.adicCompletion F, φ ((1 : E) ⊗ₜ[F] a) = (a, a))
    (Λ : Submodule (𝓞 E) (Fin k → E)) (hfin : Module.Finite (𝓞 E) Λ)
    (hsp : Submodule.span E (Λ : Set (Fin k → E)) = ⊤) :
    ∃ fr : GL (Fin k) (w.adicCompletion F), ∀ t : Fin k → w.adicCompletion F,
      (∃ x ∈ Formalism.L2.Herm.locL w Λ, ∀ a, (φ (x a)).1 = t a) ↔
        ∀ a, ((fr⁻¹ : GL (Fin k) (w.adicCompletion F)) : Matrix (Fin k) (Fin k) (w.adicCompletion F)).mulVec t a ∈
          w.adicCompletionIntegers F := by sorry
