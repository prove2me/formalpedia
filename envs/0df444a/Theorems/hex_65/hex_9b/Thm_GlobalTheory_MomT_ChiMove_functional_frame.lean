-- Prove2me | Theorems.hex_65.hex_9b.Thm_GlobalTheory_MomT_ChiMove_functional_frame
-- name    : GlobalTheory.MomT.ChiMove.functional_frame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:34:18.247752+00:00
-- url     : https://prove2.me/theorems/659b2ba9-c3e9-518d-993f-418e93d0f89d
-- title:
--   Chi Move: functional frame
-- statement:
--   The Chi Move construction uses the functional frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelDetCompanion.lean#L31-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelDetCompanion.lean#L31-L64

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_d4.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DetIdNormOneMul
import Definitions.hex_bd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimeUnder
import Definitions.hex_78.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelDetCompanion
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.ChiMove
open GlobalTheory.CharValCompare GlobalTheory.RelDetIdeal GlobalTheory.IdealTransport
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem GlobalTheory.MomT.ChiMove.functional_frame {P : HeightOneSpectrum (𝓞 E)} {N : Submodule (𝓞 E) (Sp E n)} {f : Sp E n ≃ₗ[E] Sp E n}
    (hf : IsFr P N f) (φ : Sp E n → 𝓞 E ⧸ P.asIdeal)
    (hadd : ∀ x ∈ localization₂ P.asIdeal N, ∀ y ∈ localization₂ P.asIdeal N, φ (x + y) = φ x + φ y)
    (hsm : ∀ (a : 𝓞 E), ∀ x ∈ localization₂ P.asIdeal N, φ (a • x) = Ideal.Quotient.mk P.asIdeal a * φ x) :
    ∃ c : Fin n → 𝓞 E, ∀ z ∈ stdAt E n P,
      φ (f z) = 0 ↔ P.valuation E (∑ i, algebraMap (𝓞 E) E (c i) * z i) ≤ WithZero.exp (-1 : ℤ) := by sorry
