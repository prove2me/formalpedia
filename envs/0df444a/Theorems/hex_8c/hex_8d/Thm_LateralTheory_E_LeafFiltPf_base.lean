-- Prove2me | Theorems.hex_8c.hex_8d.Thm_LateralTheory_E_LeafFiltPf_base
-- name    : LateralTheory.E.LeafFiltPf.base
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:48:51.287185+00:00
-- url     : https://prove2.me/theorems/8c8db6be-a6f4-5af0-a2ae-7e0956f615ac
-- title:
--   Leaf Filt Pf: base
-- statement:
--   The Leaf Filt Pf construction uses the base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFiltPf.lean#L113-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFiltPf.lean#L113-L121

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_2f.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_LeafFiltPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafFiltPf
variable {R : Type} [CommRing R] (K : Cx R) (F : Shv R) (n : ℤ)

theorem LateralTheory.E.LeafFiltPf.base (s : ℤ) (hs : s + n < 0) : S K F n s ⊆ {0} := by sorry
