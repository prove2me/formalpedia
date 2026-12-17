-- Prove2me | Theorems.hex_49.hex_06.Thm_PositivityTheory_Xgn_A_xgz_chow_mahler_fibrefactor_pointOf_inj
-- name    : PositivityTheory.Xgn.A_xgz_chow_mahler_fibrefactor.pointOf_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:08:00.702599+00:00
-- url     : https://prove2.me/theorems/4906379b-0ccc-5f32-944b-ce1421f08722
-- title:
--   A xgz chow mahler fibrefactor: point Of inj
-- statement:
--   The A xgz chow mahler fibrefactor construction uses the point Of inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XXgzChowMahlerFibrefactor.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XXgzChowMahlerFibrefactor.lean#L17-L23

import Mathlib
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_44.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChowFormSpecializationProportionalStatement
import Definitions.hex_a9.hex_df.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XXgzChowMahlerFibrefactor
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

theorem PositivityTheory.Xgn.A_xgz_chow_mahler_fibrefactor.pointOf_inj {n : ℕ} (h : HermNorm n) : Function.Injective h.pointOf := by sorry
