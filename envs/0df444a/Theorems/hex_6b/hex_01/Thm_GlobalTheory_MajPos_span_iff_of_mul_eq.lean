-- Prove2me | Theorems.hex_6b.hex_01.Thm_GlobalTheory_MajPos_span_iff_of_mul_eq
-- name    : GlobalTheory.MajPos.span_iff_of_mul_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:46:51.140326+00:00
-- url     : https://prove2.me/theorems/6b01d4d6-81d2-5996-b252-92266daf6182
-- title:
--   Maj Pos: span iff of mul eq
-- statement:
--   The Maj Pos construction uses the span iff of mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameArchimedeanNormal.lean#L27-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameArchimedeanNormal.lean#L27-L77

import Mathlib
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompInfRTensorInlA
import Definitions.hex_cb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbeddingArchimedeanComponentsStatement
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexWittBasisNormalFormStatement
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameArchimedeanNormal
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.MajPos
open Matrix GlobalTheory.StdPar.UnipArch

theorem GlobalTheory.MajPos.span_iff_of_mul_eq {A : Type} [CommRing A] {n r : ℕ} (M : GL (Fin n) A) (C : Matrix (Fin n) (Fin r) A)
    (N : Matrix (Fin r) (Fin r) A) (hM : M.1 * C = C + C * N) (hlt : ∀ i l, N i l ≠ 0 → i < l)
    (I : Set (Fin r)) (hI : ∀ i l, N i l ≠ 0 → l ∈ I → i ∈ I) (y : Fin n → A) :
    y ∈ Submodule.span A ((fun i => Cᵀ i) '' I) ↔ M.1 *ᵥ y ∈ Submodule.span A ((fun i => Cᵀ i) '' I) := by sorry
