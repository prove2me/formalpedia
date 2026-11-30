-- Prove2me | Theorems.hex_c7.hex_97.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_CCL__other_e0309fd683e6
-- name    : P2M_Formalism_MainNotions_flipOneThree_Pf_CCL__other_e0309fd683e6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:19:35.632569+00:00
-- url     : https://prove2.me/theorems/c797af9a-2bed-54c9-bee9-3c303a89b55b
-- title:
--   P2 M Formalism Main Notions flip One Three Pf CCL  other e0309fd683e6: P2 M Formalism Main Notions flip One Three Pf CCL  other e0309fd683e6
-- statement:
--   The P2 M Formalism Main Notions flip One Three Pf CCL  other e0309fd683e6 construction uses the P2 M Formalism Main Notions flip One Three Pf CCL  other e0309fd683e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoLowerBoundOfEdgeCount.lean#L154-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoLowerBoundOfEdgeCount.lean#L154-L161

import Definitions.hex_a4.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsUnitDetOfOneAdd
import Definitions.hex_33.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundOfEdgeCount
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {p n' : ℕ} (R : RS p n') {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ)

theorem P2M_Formalism_MainNotions_flipOneThree_Pf_CCL__other_e0309fd683e6 (t c : ℕ) (e e' : Edge R.W R.Qq (m + 1)) (he' : IsEdge p n' 1 e') (hs : e'.tgt = e.tgt)
    (hne : e' ≠ e) {x : Module.Dual R.Kf (Vsp R.Kf lam0)} (hx : x ∈ CCL' R lam0 t c e) :
    x ∈ scale (algebraMap R.O R.Kf R.w ^ (c : ℤ)) (Re' p R.ι R.σ R.w 1 lam0 e') := by sorry

alias «Formalism».«MainNotions».«flipOneThree».«Pf».«CCL'_other» := P2M_Formalism_MainNotions_flipOneThree_Pf_CCL__other_e0309fd683e6
