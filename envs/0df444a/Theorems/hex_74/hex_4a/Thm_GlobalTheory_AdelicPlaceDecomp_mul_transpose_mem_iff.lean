-- Prove2me | Theorems.hex_74.hex_4a.Thm_GlobalTheory_AdelicPlaceDecomp_mul_transpose_mem_iff
-- name    : GlobalTheory.AdelicPlaceDecomp.mul_transpose_mem_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T23:31:12.088173+00:00
-- url     : https://prove2.me/theorems/744a2e91-b3e6-55b7-8754-ae0562f17677
-- title:
--   Adelic Place Decomp: mul transpose mem iff
-- statement:
--   The Adelic Place Decomp construction uses the mul transpose mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicElementPlaceFactorization.lean#L63-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicElementPlaceFactorization.lean#L63-L75

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_d6.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPlaceDecomposition
import Definitions.hex_d2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesRight
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicElementPlaceFactorization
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
noncomputable section
open GlobalTheory GlobalTheory.AdelicPlaceDecomp
open Matrix GlobalTheory.UnitaryPlaceSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.AdelicPlaceDecomp.mul_transpose_mem_iff {n d : ℕ} (X : Spc F E n) (Y : Spc F E d) (w : Pl F) {s : AF F}
    (hs : s * idemAt w = idemAt w) {K Ki H Hi : Matrix (Fin d) (Fin d) (AE F E)} (hK : K - 1 = s • (H - 1))
    (hKi : Ki - 1 = s • (Hi - 1)) (hKK : Ki * K = 1) (s1 : ∀ γ ∈ latAtV X Y w, γ * Hᵀ ∈ latAtV X Y w)
    (s2 : ∀ γ ∈ latAtV X Y w, γ * Hiᵀ ∈ latAtV X Y w) (γ : Matrix (Fin n) (Fin d) (AE F E)) :
    γ * Kᵀ ∈ latAtV X Y w ↔ γ ∈ latAtV X Y w := by sorry
