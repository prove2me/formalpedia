-- Prove2me | Theorems.hex_7a.hex_bf.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLSmall_Close_fprod
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePLSmall.Close.fprod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:28:08.646848+00:00
-- url     : https://prove2.me/theorems/7abf196e-0ffe-588b-9ac8-f238ef8e1497
-- title:
--   Close: fprod
-- statement:
--   The Close construction uses the fprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLSmallCv.lean#L131-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLSmallCv.lean#L131-L135

import Definitions.hex_11.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFB
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Main
import Definitions.hex_c9.hex_6b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BoundedSums
import Definitions.hex_a6.hex_bb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallCv
import Theorems.hex_58.hex_00.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_fprod
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_78.hex_a3.Thm_UpperTheory_Reformulated_B_BoundedSums_prod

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

theorem Formalism.L2.FormalSeriesBounds.RowTiePLSmall.Close.fprod {ι : Type} (d : ι →₀ ℕ) {a b : ℕ → ι → MvPowerSeries σ C} (ha : ∀ i, BddS V (fun n => a n i))
    (hb : ∀ i, BddS V (fun n => b n i)) (h : ∀ i, Close V (fun n => a n i) (fun n => b n i)) :
    Close V (fun n => d.prod fun i e => a n i ^ e) (fun n => d.prod fun i e => b n i ^ e) := by sorry
