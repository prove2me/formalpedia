-- Prove2me | Theorems.hex_4d.hex_ca.Thm_P2M_LateralTheory_E_LeafFiltPf_coe_sub__051f076a76e0
-- name    : P2M_LateralTheory_E_LeafFiltPf_coe_sub__051f076a76e0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:48:19.072229+00:00
-- url     : https://prove2.me/theorems/4dcafe64-dfb2-5796-a56a-e3d44dc9e276
-- title:
--   P2 M Lateral Theory E Leaf Filt Pf coe sub  051f076a76e0: P2 M Lateral Theory E Leaf Filt Pf coe sub  051f076a76e0
-- statement:
--   The P2 M Lateral Theory E Leaf Filt Pf coe sub  051f076a76e0 construction uses the P2 M Lateral Theory E Leaf Filt Pf coe sub  051f076a76e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFiltPf.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFiltPf.lean#L12-L13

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

theorem P2M_LateralTheory_E_LeafFiltPf_coe_sub__051f076a76e0 {K L : Cx R} {m : ℤ} (a b : Cocycle K L m) :
    ((a - b : Cocycle K L m) : Cochain K L m) = (a : Cochain K L m) - (b : Cochain K L m) := by sorry

alias «LateralTheory».«E».«LeafFiltPf».«coe_sub'» := P2M_LateralTheory_E_LeafFiltPf_coe_sub__051f076a76e0
