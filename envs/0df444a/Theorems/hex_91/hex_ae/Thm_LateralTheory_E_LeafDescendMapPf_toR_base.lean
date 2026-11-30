-- Prove2me | Theorems.hex_91.hex_ae.Thm_LateralTheory_E_LeafDescendMapPf_toR_base
-- name    : LateralTheory.E.LeafDescendMapPf.toR_base
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:51:45.219181+00:00
-- url     : https://prove2.me/theorems/91aecada-db97-5ac3-8167-11ddb7a2ab86
-- title:
--   Leaf Descend Map Pf: to R base
-- statement:
--   The Leaf Descend Map Pf construction uses the to R base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDescendMapPf.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDescendMapPf.lean#L28-L30

import Definitions.hex_23.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendVCut
import Definitions.hex_45.hex_61.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendMapPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut
open LateralTheory LateralTheory.E LateralTheory.E.LeafDescendMapPf
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem LateralTheory.E.LeafDescendMapPf.toR_base (R : Subalgebra k Ω) :
    toR R ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by sorry
