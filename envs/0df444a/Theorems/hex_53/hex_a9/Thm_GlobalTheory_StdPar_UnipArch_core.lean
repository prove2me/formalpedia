-- Prove2me | Theorems.hex_53.hex_a9.Thm_GlobalTheory_StdPar_UnipArch_core
-- name    : GlobalTheory.StdPar.UnipArch.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:44:39.576566+00:00
-- url     : https://prove2.me/theorems/53a9882e-0a34-54bd-a1cb-f981239a6c81
-- title:
--   Unip Arch: core
-- statement:
--   The Unip Arch construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompInfRTensorInlA.lean#L68-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompInfRTensorInlA.lean#L68-L104

import Mathlib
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
import Definitions.hex_45.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSum
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompInfRTensorInlA
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_InertSign_core
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core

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
open scoped TensorProduct
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.StdPar GlobalTheory.StdPar.UnipArch
variable {A : Type} [CommRing A] {n r : ℕ}
variable (P : Fin r → Fin r → Prop) (hPt : ∀ i l j, P i l → P l j → P i j) (hPlt : ∀ i l, P i l → i < l)
include hPt
include hPlt

theorem GlobalTheory.StdPar.UnipArch.core (C : Matrix (Fin n) (Fin r) A) (N : Matrix (Fin r) (Fin n) A) (T : Set (Fin r))
    (hN : ∀ i v, N i v ≠ 0 → i ∈ T) (hQ : ∀ i l, (N * C) i l ≠ 0 → P i l) :
    (∀ y, (1 + C * N) *ᵥ y - y ∈ Submodule.span A ((fun i => Cᵀ i) '' T)) ∧
    (∀ j, (1 + C * N) *ᵥ Cᵀ j - Cᵀ j ∈ Submodule.span A ((fun i => Cᵀ i) '' {i | P i j})) ∧
    (∀ j y, y ∈ Submodule.span A ((fun i => Cᵀ i) '' {i | P i j}) ↔
      (1 + C * N) *ᵥ y ∈ Submodule.span A ((fun i => Cᵀ i) '' {i | P i j})) := by sorry
