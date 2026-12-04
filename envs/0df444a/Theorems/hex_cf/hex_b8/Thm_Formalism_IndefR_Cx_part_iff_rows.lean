-- Prove2me | Theorems.hex_cf.hex_b8.Thm_Formalism_IndefR_Cx_part_iff_rows
-- name    : Formalism.IndefR.Cx.part_iff_rows
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:17:08.790886+00:00
-- url     : https://prove2.me/theorems/cfb877a2-8587-5f40-8d7e-a97f6e66d05e
-- title:
--   Cx: part iff rows
-- statement:
--   The Cx construction uses the part iff rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EigSumLeComapSemi.lean#L217-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EigSumLeComapSemi.lean#L217-L242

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

theorem Formalism.IndefR.Cx.part_iff_rows (hR : X.KFormR) (hst : X.zs.Stable) {s : ℕ} (hOk : A.fam.Ok s)
    {hE : ∀ t, (A.fam.R t).Pl × ℕ → Module.End ℂ X.EE} (hH : HeckeThetaR A X hE) (p : A.fam.base.Ix)
    (ℓ : Lvl K G) (y : Fin ((A.fam.R A.fam.μ0).dZ ℓ (X.Z A.fam.μ0)) → K) :
    y ∈ (A.fam.R A.fam.μ0).part ℓ (X.Z A.fam.μ0) p.1 ↔
      X.Θ A.fam.μ0 (X.jR A.fam.μ0 ((A.fam.R A.fam.μ0).toF ℓ (X.Z A.fam.μ0) y)) ∈ X.EEp p := by sorry
