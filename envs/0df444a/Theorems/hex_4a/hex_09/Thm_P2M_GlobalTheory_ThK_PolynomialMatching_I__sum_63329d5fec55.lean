-- Prove2me | Theorems.hex_4a.hex_09.Thm_P2M_GlobalTheory_ThK_PolynomialMatching_I__sum_63329d5fec55
-- name    : P2M_GlobalTheory_ThK_PolynomialMatching_I__sum_63329d5fec55
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:43.672181+00:00
-- url     : https://prove2.me/theorems/4a093fbd-a8b0-5200-884e-e3b17a305fa9
-- title:
--   P2 M Global Theory Th K Polynomial Matching I  sum 63329d5fec55: P2 M Global Theory Th K Polynomial Matching I  sum 63329d5fec55
-- statement:
--   The P2 M Global Theory Th K Polynomial Matching I  sum 63329d5fec55 construction uses the P2 M Global Theory Th K Polynomial Matching I  sum 63329d5fec55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolMatchIff.lean#L28-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolMatchIff.lean#L28-L45

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_dc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PolynomialMatching
open scoped TensorProduct Classical
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}

theorem P2M_GlobalTheory_ThK_PolynomialMatching_I__sum_63329d5fec55 {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
    (hT : IsTriple B G X om om') {ι : Type} (s : Finset ι) (Ψ : ι → (Fin a' × Fin (a + a') → AF F) → ℂ)
    (hΨ : ∀ j ∈ s, Ψ j ∈ schA F (Fin a' × Fin (a + a'))) (hc : ∀ j ∈ s, G.M'.Conv om' (Ψ j)) (h : UA σ G.W.J) :
    G.M'.I om' (∑ j ∈ s, Ψ j) h = ∑ j ∈ s, G.M'.I om' (Ψ j) h := by sorry

alias «GlobalTheory».«ThK».«PolynomialMatching».«I'_sum» := P2M_GlobalTheory_ThK_PolynomialMatching_I__sum_63329d5fec55
