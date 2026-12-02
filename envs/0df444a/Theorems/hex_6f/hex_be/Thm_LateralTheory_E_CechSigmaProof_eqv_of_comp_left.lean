-- Prove2me | Theorems.hex_6f.hex_be.Thm_LateralTheory_E_CechSigmaProof_eqv_of_comp_left
-- name    : LateralTheory.E.CechSigmaProof.eqv_of_comp_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:43:33.099635+00:00
-- url     : https://prove2.me/theorems/6fbe9a07-063a-5fc7-a58e-2645ebaf16b6
-- title:
--   Cech Sigma Proof: eqv of comp left
-- statement:
--   The Cech Sigma Proof construction uses the eqv of comp left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EqvOfCompRight.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EqvOfCompRight.lean#L59-L64

import Definitions.hex_4b.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_ZariskiLocalCech
import Definitions.hex_7a.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_EqvOfCompRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.CechSigmaProof
variable {R : Type} [CommRing R] {F : Shv R}

theorem LateralTheory.E.CechSigmaProof.eqv_of_comp_left {E E' E'' : Spc} {f : E ⟶ E'} {g : E' ⟶ E''} (hf : Eqv R f F) (hfg : Eqv R (f ≫ g) F) :
    Eqv R g F := by sorry
