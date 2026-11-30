-- Prove2me | Theorems.hex_7f.hex_9a.Thm_LateralTheory_E_LeafObjGluePf_fp_snd
-- name    : LateralTheory.E.LeafObjGluePf.fp_snd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:05:57.150303+00:00
-- url     : https://prove2.me/theorems/7f9a300d-08bf-5137-a1cd-f0b6aea9b2dc
-- title:
--   Leaf Obj Glue Pf: fp snd
-- statement:
--   The Leaf Obj Glue Pf construction uses the fp snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafObjGluePf.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafObjGluePf.lean#L19-L21

import Definitions.hex_3f.hex_b2.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjFPPf
import Definitions.hex_74.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjGluePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafObjGluePf
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω]

theorem LateralTheory.E.LeafObjGluePf.fp_snd {X Y Z : Scheme.{0}} (q : X ⟶ Z) (g : Y ⟶ Z) (hq : FP q) : FP (pullback.snd q g) := by sorry
