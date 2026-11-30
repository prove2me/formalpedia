-- Prove2me | Theorems.hex_57.hex_0c.Thm_LateralTheory_E_LeafTermsPf_base_proper
-- name    : LateralTheory.E.LeafTermsPf.base_proper
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:18.704612+00:00
-- url     : https://prove2.me/theorems/570cc7bb-bc20-5e51-bdb2-5fc5549b4d64
-- title:
--   Leaf Terms Pf: base proper
-- statement:
--   The Leaf Terms Pf construction uses the base proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTermsPf.lean#L102-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTermsPf.lean#L102-L112

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_29.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_LeafTermsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafTermsPf
variable {R : Type} [CommRing R]
variable {Y X : Scheme.{0}} (f : Y ⟶ X)

theorem LateralTheory.E.LeafTermsPf.base_proper [IsProper f] : ∀ n : ℕ, IsProper (WidePullback.base (fun _ : Fin n => f))
  := by sorry
