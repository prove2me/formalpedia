-- Prove2me | Theorems.hex_83.hex_c5.Thm_LateralTheory_E_H0Lifting_pf_ext
-- name    : LateralTheory.E.H0Lifting.pf_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:04:09.081615+00:00
-- url     : https://prove2.me/theorems/83c5cbb5-a971-585a-b4a9-de50a3e282ab
-- title:
--   H0 Lifting: pf ext
-- statement:
--   The H0 Lifting construction uses the pf ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H0Lifting.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H0Lifting.lean#L57-L64

import Definitions.hex_d1.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism_LeafShIsoOf
import Definitions.hex_36.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_H0Lifting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.H0Lifting
open LateralTheory.E.LeafDegCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafShIsoPf

theorem LateralTheory.E.H0Lifting.pf_ext {B : Scheme.{0}} {q : ℕ} {U : B.Etale} {F : B.Etaleᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} (ZMod q))}
    (f g : (PF B q).obj U ⟶ F) (h : f.app (op U) (gen q (𝟙 U)) = g.app (op U) (gen q (𝟙 U))) : f = g := by sorry
