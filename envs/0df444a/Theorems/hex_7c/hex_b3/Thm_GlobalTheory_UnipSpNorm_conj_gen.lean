-- Prove2me | Theorems.hex_7c.hex_b3.Thm_GlobalTheory_UnipSpNorm_conj_gen
-- name    : GlobalTheory.UnipSpNorm.conj_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:20:18.535545+00:00
-- url     : https://prove2.me/theorems/7cb3670e-758b-5e45-a734-b9a39c172fae
-- title:
--   Unip Sp Norm: conj gen
-- statement:
--   The Unip Sp Norm construction uses the conj gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleCosetOrbitUnipotent.lean#L59-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleCosetOrbitUnipotent.lean#L59-L85

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_a5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetOrbitUnipotent
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.UnipSpNorm
open GlobalTheory.ThKLiftCusp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.UnipSpNorm.conj_gen {d j : ℕ} (W : Spc F E d) (Y : Matrix (Fin d) (Fin j) E) (g : UA σ W.J)
    (C C' : Matrix (Fin j) (Fin j) (AE F E)) (hC : mat g * incM F Y = incM F Y * C)
    (hC' : mat g⁻¹ * incM F Y = incM F Y * C') (u : UA σ W.J)
    (hu : u ∈ {u : UA σ W.J | mat u * incM F Y = incM F Y ∧
      (∀ z, (∀ k, formA σ W.J z (incV F fun i => Y i k) = 0) → ∃ a, mat u *ᵥ z = z + incM F Y *ᵥ a) ∧
      ∀ z k, formA σ W.J (mat u *ᵥ z - z) (incV F fun i => Y i k) = 0}) :
    g * u * g⁻¹ ∈ {u : UA σ W.J | mat u * incM F Y = incM F Y ∧
      (∀ z, (∀ k, formA σ W.J z (incV F fun i => Y i k) = 0) → ∃ a, mat u *ᵥ z = z + incM F Y *ᵥ a) ∧
      ∀ z k, formA σ W.J (mat u *ᵥ z - z) (incV F fun i => Y i k) = 0} := by sorry
