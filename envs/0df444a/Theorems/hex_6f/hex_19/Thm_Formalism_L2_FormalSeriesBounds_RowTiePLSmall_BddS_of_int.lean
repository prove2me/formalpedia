-- Prove2me | Theorems.hex_6f.hex_19.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLSmall_BddS_of_int
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePLSmall.BddS.of_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:27:46.39587+00:00
-- url     : https://prove2.me/theorems/6f19aab9-939d-5e37-9b0a-81d801a53363
-- title:
--   Bdd S: of int
-- statement:
--   The Bdd S construction uses the of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLSmallCv.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLSmallCv.lean#L55-L56

import Definitions.hex_11.hex_12.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFB
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Main
import Definitions.hex_c9.hex_6b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BoundedSums
import Definitions.hex_a6.hex_bb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallCv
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

theorem Formalism.L2.FormalSeriesBounds.RowTiePLSmall.BddS.of_int {f : ℕ → MvPowerSeries σ C} (h : ∀ n, IntS V (f n)) : BddS V f := by sorry
