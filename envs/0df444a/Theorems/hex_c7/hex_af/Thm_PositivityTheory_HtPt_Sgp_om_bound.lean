-- Prove2me | Theorems.hex_c7.hex_af.Thm_PositivityTheory_HtPt_Sgp_om_bound
-- name    : PositivityTheory.HtPt.Sgp.om_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:52:42.350643+00:00
-- url     : https://prove2.me/theorems/c7af6aff-97cd-43fe-ae44-46c5121406eb
-- title:
--   Sgp: om bound
-- statement:
--   The Sgp construction uses the om bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ValCastSub.lean#L59-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ValCastSub.lean#L59-L96

import Mathlib
import Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CompMemAddFun
import Definitions.hex_32.hex_38.Def_ReciprocityTheory_DualLattices_HasLenLeOfSurj
import Definitions.hex_ac.hex_90.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ValCastSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {R : Type} [CommRing R]
variable {C : Type} [Field C] [Algebra R C] {v : Valuation C NNReal}

theorem PositivityTheory.HtPt.Sgp.om_bound (hv : v.Integers R) {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]
    (AA : HopfOrder (C := C) R N) {p g : ℕ} (Dv : AA.carrier →ₗ[R] LieDualModP p R g) (hD : IsDerAt0 _ Dv)
    (S : Set (Fin g → R)) (hS : Submodule.span R S = ⊤)
    (hs : ∀ u ∈ S, ∃ f : AA.carrier, f.1 0 = 0 ∧ Dv f = Submodule.Quotient.mk u) {cO : NNReal}
    (hO : HasLen v R (OmAA AA.carrier) cO) : cO ≤ v (p : C) ^ g := by sorry
