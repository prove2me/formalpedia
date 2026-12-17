-- Prove2me | Theorems.hex_86.hex_6f.Thm_PositivityTheory_Xgn_A_xgz_chow_mahler_fibrefactor_row_succ
-- name    : PositivityTheory.Xgn.A_xgz_chow_mahler_fibrefactor.row_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:08:00.761015+00:00
-- url     : https://prove2.me/theorems/866f0db2-68e8-5366-b869-e709cc3d3210
-- title:
--   A xgz chow mahler fibrefactor: row succ
-- statement:
--   The A xgz chow mahler fibrefactor construction uses the row succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XXgzChowMahlerFibrefactor.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XXgzChowMahlerFibrefactor.lean#L30-L34

import Mathlib
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_44.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChowFormSpecializationProportionalStatement
import Definitions.hex_a9.hex_df.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XXgzChowMahlerFibrefactor
import Theorems.hex_f0.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_row_succ_d11e887ddc36

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_xgz_chow_mahler_fibrefactor

theorem PositivityTheory.Xgn.A_xgz_chow_mahler_fibrefactor.row_succ {n e : ℕ} {S : Set (EuclideanSpace ℂ (Fin n))} {π : Fin (e + 1) → Fin n → ℂ}
    {y : EuclideanSpace ℂ (Fin n)} (hy : y ∈ fibrePts S π) (i : Fin e) :
    ∑ j, π i.succ j * y j = 0 := by sorry
