-- Prove2me | Theorems.hex_c4.hex_fa.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLSmall_Close_pow
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePLSmall.Close.pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:28:05.407124+00:00
-- url     : https://prove2.me/theorems/c4fa0185-51c7-5651-ab6d-79777fe6c03e
-- title:
--   Close: pow
-- statement:
--   The Close construction uses the pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLSmallCv.lean#L112-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLSmallCv.lean#L112-L116

import Definitions.hex_11.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFB
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Main
import Definitions.hex_c9.hex_6b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BoundedSums
import Definitions.hex_a6.hex_bb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallCv
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_13.hex_cd.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Ord_pow
import Theorems.hex_a2.hex_dd.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_pow
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePLSmall
open PartialDerivEval RowTiePE0 RowTiePProj
variable {C : Type} [Field C] {V : VF C}
variable {σ : Type}

theorem Formalism.L2.FormalSeriesBounds.RowTiePLSmall.Close.pow {a b : ℕ → MvPowerSeries σ C} (ha : BddS V a) (hb : BddS V b) (h : Close V a b) (k : ℕ) :
    Close V (fun n => a n ^ k) (fun n => b n ^ k) := by sorry
