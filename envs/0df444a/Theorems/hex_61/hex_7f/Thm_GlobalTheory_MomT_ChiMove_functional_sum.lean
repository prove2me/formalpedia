-- Prove2me | Theorems.hex_61.hex_7f.Thm_GlobalTheory_MomT_ChiMove_functional_sum
-- name    : GlobalTheory.MomT.ChiMove.functional_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:34:18.20906+00:00
-- url     : https://prove2.me/theorems/617f6520-40f3-5c4c-99ed-f8bf1b6417e2
-- title:
--   Chi Move: functional sum
-- statement:
--   The Chi Move construction uses the functional sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelDetCompanion.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelDetCompanion.lean#L19-L29

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_d4.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DetIdNormOneMul
import Definitions.hex_bd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimeUnder
import Definitions.hex_78.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelDetCompanion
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
omit [StarRing E]

theorem GlobalTheory.MomT.ChiMove.functional_sum {P : HeightOneSpectrum (𝓞 E)} (M : Submodule (𝓞 E) (Sp E n)) (φ : Sp E n → 𝓞 E ⧸ P.asIdeal)
    (hadd : ∀ x ∈ M, ∀ y ∈ M, φ (x + y) = φ x + φ y)
    (hsm : ∀ (a : 𝓞 E), ∀ x ∈ M, φ (a • x) = Ideal.Quotient.mk P.asIdeal a * φ x)
    {ι : Type} (S : Finset ι) (r : ι → 𝓞 E) (v : ι → Sp E n) (hv : ∀ i, v i ∈ M) :
    φ (∑ i ∈ S, r i • v i) = ∑ i ∈ S, Ideal.Quotient.mk P.asIdeal (r i) * φ (v i) := by sorry
