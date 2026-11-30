-- Prove2me | Theorems.hex_4c.hex_3e.Thm_GlobalTheory_SlopeGal_tw_mem_span
-- name    : GlobalTheory.SlopeGal.tw_mem_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:16:28.201352+00:00
-- url     : https://prove2.me/theorems/4c3e9900-9e05-5491-b734-12bf74d20695
-- title:
--   Slope Gal: tw mem span
-- statement:
--   The Slope Gal construction uses the tw mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeExtendedLatticeGaloisLe.lean#L231-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeExtendedLatticeGaloisLe.lean#L231-L241

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
import Definitions.hex_a0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxSlopeExtendedLatticeGaloisLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module Matrix
noncomputable section
open GlobalTheory GlobalTheory.SlopeGal
open GlobalTheory.SlopeExt
variable {K K' V V' : Type} [Field K] [Field K'] [Algebra K K'] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K' V'] {n : ℕ} (b : Basis (Fin n) K V) (ι : V →ₛₗ[algebraMap K K'] V')
variable (c : V' →ₗ[K'] Fin n → K')
variable {b ι c}
variable [NumberField K] [NumberField K'] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Module (𝓞 K') V']
  [IsScalarTower (𝓞 K') K' V']

theorem GlobalTheory.SlopeGal.tw_mem_span (hc : ∀ a : Fin n → K', c (∑ k, a k • ι (b k)) = a) (g : K' ≃ₐ[K] K') (s : Set V) {x : V'}
    (hx : x ∈ Submodule.span (𝓞 K') (ι '' s)) : tw b ι c g.toLinearMap x ∈ Submodule.span (𝓞 K') (ι '' s) := by sorry
