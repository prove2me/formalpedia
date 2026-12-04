-- Prove2me | Theorems.hex_d9.hex_55.Thm_Formalism_IndefR_Cx_kerStabR_of
-- name    : Formalism.IndefR.Cx.kerStabR_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:14:29.688657+00:00
-- url     : https://prove2.me/theorems/d95525d2-e7e0-5766-970f-dc8664e62dbb
-- title:
--   Cx: ker Stab R of
-- statement:
--   The Cx construction uses the ker Stab R of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EigSumLeComapSemi.lean#L186-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EigSumLeComapSemi.lean#L186-L191

import Mathlib
import Definitions.hex_75.hex_dd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxToPkgFamIn
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_cb.hex_fd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MapPowSub
import Definitions.hex_7a.hex_e8.Def_Formalism_LocalToGlobal_IndefiniteReal_EigSumLeComapSemi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
variable (A : FamIn K G Pl0 T m) (X : CxData A.fam.amb)
variable {A X}

theorem Formalism.IndefR.Cx.kerStabR_of {hE : ∀ t, (A.fam.R t).Pl × ℕ → Module.End ℂ X.EE} (hH : HeckeThetaR A X hE)
    (hG : ∀ t (g : G) (u : X.FC t), X.Θ t u = 0 → X.Θ t (X.opC t (Sum.inr g) u) = 0) : X.KerStabR := by sorry
