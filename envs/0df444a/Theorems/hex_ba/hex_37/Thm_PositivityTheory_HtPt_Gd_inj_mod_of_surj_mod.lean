-- Prove2me | Theorems.hex_ba.hex_37.Thm_PositivityTheory_HtPt_Gd_inj_mod_of_surj_mod
-- name    : PositivityTheory.HtPt.Gd.inj_mod_of_surj_mod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:48:18.150132+00:00
-- url     : https://prove2.me/theorems/ba37e164-fe17-542e-a15c-4b72fd14edc1
-- title:
--   Gd: inj mod of surj mod
-- statement:
--   The Gd construction uses the inj mod of surj mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GdSplit.lean#L24-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GdSplit.lean#L24-L66

import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_0a.hex_76.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gd

theorem PositivityTheory.HtPt.Gd.inj_mod_of_surj_mod {A : Type} [CommRing A] [IsDomain A] {P : Type} [AddCommGroup P]
    [Module A P] [Module.Finite A P] [Module.IsTorsionFree A P] {N : ℕ} (a : A)
    (φ : (Fin N → A) →ₗ[A] P) (hN : (N : Cardinal) ≤ Module.rank A P)
    (hs : ∀ y, ∃ x y', y = φ x + a • y') (x : Fin N → A) (y : P) (hx : φ x = a • y) :
    ∃ x', x = a • x' := by sorry
