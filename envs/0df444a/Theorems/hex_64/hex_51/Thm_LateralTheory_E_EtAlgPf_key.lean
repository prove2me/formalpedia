-- Prove2me | Theorems.hex_64.hex_51.Thm_LateralTheory_E_EtAlgPf_key
-- name    : LateralTheory.E.EtAlgPf.key
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:24.505498+00:00
-- url     : https://prove2.me/theorems/6451cc94-c311-510e-b6d4-1a2163ab350c
-- title:
--   Et Alg Pf: key
-- statement:
--   The Et Alg Pf construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtAlgPf.lean#L7-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtAlgPf.lean#L7-L40

import Definitions.hex_8c.hex_73.Def_Development_EtaleCohomology_EtaleSheaves_AlgResPropsPf
import Definitions.hex_c8.hex_fb.Def_Development_EtaleCohomology_EtaleSheaves_EtAlgPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.EtAlgPf

theorem LateralTheory.E.EtAlgPf.key (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B] (Q : Ideal B) [Q.IsPrime]
    (c : B) : ∃ p : Polynomial A, (∃ n, algebraMap A B (p.coeff n) ∉ Q) ∧ p.eval₂ (algebraMap A B) c ∈ Q := by sorry
