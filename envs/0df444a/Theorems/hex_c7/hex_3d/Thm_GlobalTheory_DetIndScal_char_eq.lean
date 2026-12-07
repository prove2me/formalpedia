-- Prove2me | Theorems.hex_c7.hex_3d.Thm_GlobalTheory_DetIndScal_char_eq
-- name    : GlobalTheory.DetIndScal.char_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:02:44.665436+00:00
-- url     : https://prove2.me/theorems/c73d6309-6294-56f1-957c-089248a7e4be
-- title:
--   Det Ind Scal: char eq
-- statement:
--   The Det Ind Scal construction uses the char eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedCharIntertwiningUnif.lean#L65-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedCharIntertwiningUnif.lean#L65-L95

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
import Theorems.hex_89.hex_cd.Thm_GlobalTheory_NormSignInert_char_eq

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

theorem GlobalTheory.DetIndScal.char_eq (ν β : kˣ →* ℂˣ) (a a' : ℕ) (p : GL (Fin (a + a')) k) (h1 : p ∈ parab k (e2 a a'))
    (h2 : p ∈ parab k (blocks a a')) :
    (deltaHalf k (fun c : Fin 2 => Fin (![a, a'] c)) (leviProj k (e2 a a') ⟨p, h1⟩) : ℂ) *
      (GlobalTheory.ThK.DetProd.twoDet a a' (ν * β) β (leviProj k (e2 a a') ⟨p, h1⟩) : ℂ) =
      (parChar ν β a a' ⟨p, h2⟩ : ℂ) := by sorry
