-- Prove2me | Theorems.hex_c8.hex_4b.Thm_GlobalTheory_DetIndScal_factor_through_detInd
-- name    : GlobalTheory.DetIndScal.factor_through_detInd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:02:18.83928+00:00
-- url     : https://prove2.me/theorems/c84b16b4-d1a2-522d-9600-86080f263aef
-- title:
--   Det Ind Scal: factor through det Ind
-- statement:
--   The Det Ind Scal construction uses the factor through det Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedCharIntertwiningUnif.lean#L143-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedCharIntertwiningUnif.lean#L143-L286

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_11.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankSB
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_0d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRankDeficientReductionStatement
import Definitions.hex_b8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedScalarIrreducibleStatement
import Definitions.hex_65.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreMemInducedSpaceStatement
import Definitions.hex_d6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabilizerSchwartzBruhatStatement
import Definitions.hex_33.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableFullRankFibreStatement
import Definitions.hex_b4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreZeroMemCoinvariantsStatement
import Definitions.hex_00.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanCharacterTranslatesCoinvariant
import Definitions.hex_b3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedCharIntertwiningUnif
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThK.MidJac GlobalTheory.CuspBlock
noncomputable section
open GlobalTheory GlobalTheory.DetIndScal
open Matrix GlobalTheory.RankFibre
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open GlobalTheory.SplitFlip

theorem GlobalTheory.DetIndScal.factor_through_detInd : GlobalTheory.Published.BernsteinUnitaryProductIrreducible →
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a a' : ℕ)
    (ν β : kˣ →* ℂˣ), IsSmoothChar ν → IsUnitaryChar ν → IsSmoothChar β → IsUnitaryChar β →
    ∀ ϖ : kˣ, GlobalTheory.SplitFlip.IsUnif ϖ → ν ϖ ≠ 1 →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (R : GL (Fin (a + a')) k → W → W)
      (L : (Matrix (Fin a) (Fin (a + a')) k → ℂ) →ₗ[ℂ] W),
      (∀ (g : GL (Fin a) k), ∀ Ψ ∈ GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + a')) k), L (GlobalTheory.SplitFlip.omA ν β g 1 Ψ) = L Ψ) →
      (∀ (h : GL (Fin (a + a')) k), ∀ Ψ ∈ GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + a')) k),
        L (GlobalTheory.SplitFlip.omA ν β 1 h Ψ) = R h (L Ψ)) →
      ∃ T : IndSp (e2 a a') (ofChar (GlobalTheory.ThK.DetProd.twoDet a a' (ν * β) β)) →ₗ[ℂ] W,
        (∀ h y, T (detInd a a' (ν * β) β h y) = R h (T y)) ∧
        ∀ Ψ ∈ GlobalTheory.WeilM.SB (Matrix (Fin a) (Fin (a + a')) k), ∃ y, L Ψ = T y := by sorry
