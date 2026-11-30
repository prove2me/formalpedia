-- Prove2me | Theorems.hex_d2.hex_bb.Thm_GlobalTheory_InvDescent_finite_quot
-- name    : GlobalTheory.InvDescent.finite_quot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:15:09.780329+00:00
-- url     : https://prove2.me/theorems/d2bba91a-9196-52a1-918b-67471fbe7221
-- title:
--   Inv Descent: finite quot
-- statement:
--   The Inv Descent construction uses the finite quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamFilInvariantJumpDescendsFinExt.lean#L115-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamFilInvariantJumpDescendsFinExt.lean#L115-L132

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilInvariantJumpDescendsFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
open GlobalTheory GlobalTheory.InvDescent
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.InvDescent.finite_quot (K E : FinExt l) : Finite (↥(GK K) ⧸ (GK E).subgroupOf (GK K)) := by sorry
