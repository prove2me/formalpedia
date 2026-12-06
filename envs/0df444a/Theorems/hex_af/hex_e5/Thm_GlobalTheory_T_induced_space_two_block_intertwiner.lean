-- Prove2me | Theorems.hex_af.hex_e5.Thm_GlobalTheory_T_induced_space_two_block_intertwiner
-- name    : GlobalTheory.T.induced_space_two_block_intertwiner
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:27:47.529497+00:00
-- url     : https://prove2.me/theorems/afe5054f-33c8-5e81-a344-49351f706ddc
-- title:
--   T: induced space two block intertwiner
-- statement:
--   The T construction uses the induced space two block intertwiner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedSpaceTwoBlockIntertwinerStatement.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedSpaceTwoBlockIntertwinerStatement.lean#L20-L31

import Mathlib
import Definitions.hex_39.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedSpaceTwoBlockIntertwiner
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
import Definitions.hex_48.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedSpaceTwoBlockIntertwinerStatement
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.induced_space_two_block_intertwiner : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (m n : ℕ) (ν χ : kˣ →* ℂˣ), IsSmoothChar χ → ∀ (ε : Bool) (C : GL (Fin (m + n)) k),
    ∃ (b : Fin 2 → ℕ) (hb : b 0 + b 1 = m + n) (χ' : Fin 2 → kˣ →* ℂˣ)
      (T : GlobalTheory.FullRankCoinv.indSp k n (m + n) ν →ₗ[ℂ] IndSp (pairPlace b hb) (ofChar (pairChar k b χ'))),
      ((b 0 = m ∧ b 1 = n ∧ χ' 0 = χ ∧ χ' 1 = χ * ν⁻¹) ∨ (b 0 = n ∧ b 1 = m ∧ χ' 0 = (χ * ν⁻¹)⁻¹ ∧ χ' 1 = χ⁻¹)) ∧
      Function.Bijective T ∧
      ∀ (f : GL (Fin (m + n)) k → ℂ) (hf : f ∈ GlobalTheory.FullRankCoinv.indSp k n (m + n) ν) (g M : GL (Fin (m + n)) k),
        M.1 = C.1 * (if ε then ((g⁻¹ : GL (Fin (m + n)) k).1)ᵀ else g.1) * (C⁻¹ : GL (Fin (m + n)) k).1 →
        ∀ hf' : (fun x => ((χ (GlobalTheory.SplitFlip.gdet M) : ℂ) * GlobalTheory.SplitFlip.apow (GlobalTheory.SplitFlip.gdet M) ((n : ℂ) / 2)) *
            f (x * M)) ∈ GlobalTheory.FullRankCoinv.indSp k n (m + n) ν,
          T ⟨_, hf'⟩ = pairInd k b hb χ' g (T ⟨f, hf⟩) := by sorry
