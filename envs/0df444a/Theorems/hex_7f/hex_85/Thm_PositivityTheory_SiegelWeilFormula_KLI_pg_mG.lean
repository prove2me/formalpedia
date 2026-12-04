-- Prove2me | Theorems.hex_7f.hex_85.Thm_PositivityTheory_SiegelWeilFormula_KLI_pg_mG
-- name    : PositivityTheory.SiegelWeilFormula.KLI.pg_mG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:56:00.302414+00:00
-- url     : https://prove2.me/theorems/7f8590b0-6008-5cc4-a465-bf8bd60c53b4
-- title:
--   KLI: pg m G
-- statement:
--   The KLI construction uses the pg m G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/UnitDetOfUnitary.lean#L103-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalOperatorBlocks/UnitDetOfUnitary.lean#L103-L118

import Definitions.hex_f0.hex_ad.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_IntegrandMono
import Definitions.hex_fc.hex_bc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_MobJJDiag
import Definitions.hex_44.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_EqZeroOfEvalReal
import Definitions.hex_d8.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_UnitDetOfUnitary
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
open Complex MvPolynomial
variable {sg : ℤˣ} {L : LOp m n}

theorem PositivityTheory.SiegelWeilFormula.KLI.pg_mG (h : LocHyp sg L) {a : Matrix (Fin n) (Fin n) ℂ} (ha : IsUnit a.det) {d : ℕ}
    {Z : Matrix (Fin n) (Fin n) ℂ} {f : (Fin m → Fin n → ℂ) → ℂ} (hf : IsSw f) (hp : IsPG sg d Z f) :
    IsPG sg d (mob (mR (mG a)) Z) (L (mG a) f) := by sorry
