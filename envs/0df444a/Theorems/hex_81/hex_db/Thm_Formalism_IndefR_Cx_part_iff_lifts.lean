-- Prove2me | Theorems.hex_81.hex_db.Thm_Formalism_IndefR_Cx_part_iff_lifts
-- name    : Formalism.IndefR.Cx.part_iff_lifts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:17:02.052008+00:00
-- url     : https://prove2.me/theorems/81db0698-ea83-5cff-b2ea-37e0ef9a2778
-- title:
--   Cx: part iff lifts
-- statement:
--   The Cx construction uses the part iff lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EigSumLeComapSemi.lean#L244-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EigSumLeComapSemi.lean#L244-L269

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

theorem Formalism.IndefR.Cx.part_iff_lifts (hL : X.KFormL) (hst : X.zs.Stable) {s : ℕ} (hOk : A.fam.Ok s)
    {hW : ∀ j t, (A.fam.L j t).Pl × ℕ → Module.End ℂ (X.W j)} (hH : HeckeThetaL A X hW) (j : Fin m)
    (p : A.fam.base.Ix) (ℓ : Lvl K G) (y : Fin ((A.fam.L j A.fam.μ0).dZ ℓ (X.Zl j A.fam.μ0)) → K) :
    y ∈ (A.fam.L j A.fam.μ0).part ℓ (X.Zl j A.fam.μ0) (A.fam.tr j p.1) ↔
      X.θ' j A.fam.μ0 (X.jL j A.fam.μ0 ((A.fam.L j A.fam.μ0).toF ℓ (X.Zl j A.fam.μ0) y)) ∈ X.Wp j p := by sorry
