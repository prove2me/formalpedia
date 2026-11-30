-- Prove2me | Theorems.hex_cb.hex_8a.Thm_LateralTheory_E_t_D3Cut_slantCo_v_ne
-- name    : LateralTheory.E.t_D3Cut.slantCo_v_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:42:53.576524+00:00
-- url     : https://prove2.me/theorems/cb8aec98-56ff-5b5c-975b-9395bb0bff86
-- title:
--   t D3 Cut: slant Co v ne
-- statement:
--   The t D3 Cut construction uses the slant Co v ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleGroupHomologySlantOfDeltaCochain.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleGroupHomologySlantOfDeltaCochain.lean#L62-L63

import Definitions.hex_6a.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterDThree
import Definitions.hex_03.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_EtaleGroupHomologySlantOfDeltaCochain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_D3Cut
variable (R : Type) [CommRing R] {Γ : Type} [Group Γ] (X : Scheme.{0}) {m : ℕ}

theorem LateralTheory.E.t_D3Cut.slantCo_v_ne (c : (Fin m → Γ) →₀ R) (p p' : ℤ) (h : p + -(m : ℤ) = p') (hp : p ≠ 0) :
    (slantCo R X c).v p p' h = 0 := by sorry
