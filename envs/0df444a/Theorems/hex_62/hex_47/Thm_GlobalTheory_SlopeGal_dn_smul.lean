-- Prove2me | Theorems.hex_62.hex_47.Thm_GlobalTheory_SlopeGal_dn_smul
-- name    : GlobalTheory.SlopeGal.dn_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:11:13.96433+00:00
-- url     : https://prove2.me/theorems/6247180a-4cc5-5ad3-a2a1-05e296901756
-- title:
--   Slope Gal: dn smul
-- statement:
--   The Slope Gal construction uses the dn smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeExtendedLatticeGaloisLe.lean#L159-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxSlopeExtendedLatticeGaloisLe.lean#L159-L165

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

theorem GlobalTheory.SlopeGal.dn_smul (hc : ∀ a : Fin n → K', c (∑ k, a k • ι (b k)) = a) (f : K' →ₗ[K] K) (a : K') (v : V) :
    dn b c f (a • ι v) = f a • v := by sorry
