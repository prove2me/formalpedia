-- Prove2me | Theorems.hex_bc.hex_7e.Thm_GlobalTheory_SlopeGal_tw_map
-- name    : GlobalTheory.SlopeGal.tw_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:20:49.415315+00:00
-- url     : https://prove2.me/theorems/bc7e0bd1-3290-5c1b-a3fe-5ab1fd2a5542
-- title:
--   Slope Gal: tw map
-- statement:
--   The Slope Gal construction uses the tw map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeExtendedLatticeGaloisLe.lean#L167-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeExtendedLatticeGaloisLe.lean#L167-L172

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

theorem GlobalTheory.SlopeGal.tw_map (hc : ∀ a : Fin n → K', c (∑ k, a k • ι (b k)) = a) (g : K' ≃ₐ[K] K') (v : V) :
    tw b ι c g.toLinearMap (ι v) = ι v := by sorry
