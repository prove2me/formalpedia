-- Prove2me | Theorems.hex_a0.hex_a8.Thm_GlobalTheory_ConjCartan_mapMatrix_transpose
-- name    : GlobalTheory.ConjCartan.mapMatrix_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:55:15.223894+00:00
-- url     : https://prove2.me/theorems/a0a8ee89-5d45-5bc5-bbe6-90d9fcd6e89f
-- title:
--   Conj Cartan: map Matrix transpose
-- statement:
--   The Conj Cartan construction uses the map Matrix transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanInvolutionSystemsConjArchimedeanUnitary.lean#L127-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanInvolutionSystemsConjArchimedeanUnitary.lean#L127-L128

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanInvolutionConjOfPosDef
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_fa.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportedAtInfinityAdeleWithComplexComponeStatement
import Definitions.hex_50.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportedAtInfinityAdeleEqZeroOfComplexComponentStatement
import Definitions.hex_8f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPlaceComponentAdeleConjugationEqComplexConjStatement
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanInvolutionSystemsConjArchimedeanUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ConjCartan

theorem GlobalTheory.ConjCartan.mapMatrix_transpose {R S : Type} [Semiring R] [Semiring S] (f : R →+* S) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : f.mapMatrix Aᵀ = (f.mapMatrix A)ᵀ := by sorry
