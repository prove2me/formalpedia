-- Prove2me | Theorems.hex_ac.hex_0f.Thm_LateralTheory_E_LeafTermsPf_etale_chain_complex_degree_zero_incl_proj_eq_id
-- name    : LateralTheory.E.LeafTermsPf.etale_chain_complex_degree_zero_incl_proj_eq_id
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:40.083643+00:00
-- url     : https://prove2.me/theorems/ac0fb0d2-4721-5c6f-a334-a822753c4a87
-- title:
--   Leaf Terms Pf: etale chain complex degree zero incl proj eq id
-- statement:
--   The Leaf Terms Pf construction uses the etale chain complex degree zero incl proj eq id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTermsPf.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTermsPf.lean#L51-L53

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

theorem LateralTheory.E.LeafTermsPf.etale_chain_complex_degree_zero_incl_proj_eq_id (P : PSh) : LateralTheory.E.LeafSSCut.incl0 ((chains R).obj (disc.obj P)) ≫ proj0 P = 𝟙 _ := by sorry
