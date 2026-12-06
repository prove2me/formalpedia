-- Prove2me | Theorems.hex_49.hex_23.Thm_GlobalTheory_T_exists_galois_rep_base_change_twist
-- name    : GlobalTheory.T.exists_galois_rep_base_change_twist
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:47:35.240958+00:00
-- url     : https://prove2.me/theorems/4923f0a1-8e8d-5670-8476-ba3de5002ae8
-- title:
--   T: exists galois rep base change twist
-- statement:
--   The T construction uses the exists galois rep base change twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisRepBaseChangeTwistStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisRepBaseChangeTwistStatement.lean#L8-L9

import Mathlib
import Definitions.hex_20.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChangeTwist
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeE
import Definitions.hex_e8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChangeTwistStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_galois_rep_base_change_twist : ∀ D : D7, SumRepresentations.tie0 D → SumRepresentations.adm2 D → ∀ (i : D.nd.Loc) (PI : D.naut.AV i) (Pa : List (Part D.naut.CG)), IsBCV D.nd D.naut i PI Pa → ∃ ρ : GE D.nd →* GL (Fin D.R.nV) (Qbar (D.nd.l i)), SumRepresentations.At.ContQ D.nd i ρ ∧ IsSSRep ρ ∧ ∀ w, SumRepresentations.At.WDok D.nd D.naut i ρ w ∧ D.naut.wdOf i ρ w = D.naut.lpTw (isoLoc D.nd D.naut Pa w) ((1 - (D.R.nV : ℝ)) / 2) := by sorry
