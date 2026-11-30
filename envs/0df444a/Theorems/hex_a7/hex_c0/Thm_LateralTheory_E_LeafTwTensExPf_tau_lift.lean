-- Prove2me | Theorems.hex_a7.hex_c0.Thm_LateralTheory_E_LeafTwTensExPf_tau_lift
-- name    : LateralTheory.E.LeafTwTensExPf.tau_lift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:36.636357+00:00
-- url     : https://prove2.me/theorems/a7c02e6b-5ab3-4940-9ab6-76e0f94764cd
-- title:
--   Leaf Tw Tens Ex Pf: tau lift
-- statement:
--   The Leaf Tw Tens Ex Pf construction uses the tau lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensExPf.lean#L156-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensExPf.lean#L156-L159

import Definitions.hex_16.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPf
import Definitions.hex_9f.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwTensExPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwTensExPf
open Classical
variable {R : Type} [CommRing R] (I J : Cx R)

theorem LateralTheory.E.LeafTwTensExPf.tau_lift (U : Scheme.{0}) (w : ℤ) : (tau I J).lift U w = un I J U w := by sorry
