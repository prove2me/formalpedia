-- Prove2me | Theorems.hex_57.hex_c9.Thm_LateralTheory_E_t_D3Cut_slantCo_v
-- name    : LateralTheory.E.t_D3Cut.slantCo_v
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:42:47.817369+00:00
-- url     : https://prove2.me/theorems/57c932b6-8f7c-5e3a-9608-fb208f00eb65
-- title:
--   t D3 Cut: slant Co v
-- statement:
--   The t D3 Cut construction uses the slant Co v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleGroupHomologySlantOfDeltaCochain.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleGroupHomologySlantOfDeltaCochain.lean#L59-L60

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

theorem LateralTheory.E.t_D3Cut.slantCo_v (c : (Fin m → Γ) →₀ R) : (slantCo R X c).v 0 (-(m : ℤ)) (zero_add _) = slantV R X c := by sorry
