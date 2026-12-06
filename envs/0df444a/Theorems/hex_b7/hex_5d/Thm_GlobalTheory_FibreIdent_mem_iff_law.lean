-- Prove2me | Theorems.hex_b7.hex_5d.Thm_GlobalTheory_FibreIdent_mem_iff_law
-- name    : GlobalTheory.FibreIdent.mem_iff_law
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:14:25.908814+00:00
-- url     : https://prove2.me/theorems/b75dcf34-2fc4-5383-af02-6dd13f3625cc
-- title:
--   Fibre Ident: mem iff law
-- statement:
--   The Fibre Ident construction uses the mem iff law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedSpaceTwoBlockIntertwiner.lean#L151-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedSpaceTwoBlockIntertwiner.lean#L151-L188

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
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_e8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedTwoBlockEquiv
import Definitions.hex_39.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedSpaceTwoBlockIntertwiner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FibreIdent
open Filter Topology Matrix
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a a' N : ℕ}

theorem GlobalTheory.FibreIdent.mem_iff_law (m n : ℕ) (ν : kˣ →* ℂˣ) {χ : kˣ →* ℂˣ} (hχ : IsSmoothChar χ) (f : GL (Fin (m + n)) k → ℂ) :
    f ∈ GlobalTheory.FullRankCoinv.indSp k n (m + n) ν ↔
      Law (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)) χ (χ * ν⁻¹) (fun x => tw χ ((n : ℂ) / 2) x * f x) := by sorry
