-- Prove2me | Theorems.hex_da.hex_f3.Thm_P2M_LateralTheory_E_Gluing__orth_03ec860fb072
-- name    : P2M_LateralTheory_E_Gluing__orth_03ec860fb072
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:13.159554+00:00
-- url     : https://prove2.me/theorems/daf31ea1-f6bd-58cc-8eb6-0e76aa79e95f
-- title:
--   P2 M Lateral Theory E Gluing  orth 03ec860fb072: P2 M Lateral Theory E Gluing  orth 03ec860fb072
-- statement:
--   The P2 M Lateral Theory E Gluing  orth 03ec860fb072 construction uses the P2 M Lateral Theory E Gluing  orth 03ec860fb072 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GlueOf.lean#L8-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GlueOf.lean#L8-L50

import Definitions.hex_5f.hex_b0.Def_Development_EtaleCohomology_EtaleSheaves_FinEtSectionPf
import Definitions.hex_e4.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_GlueOf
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
open LateralTheory LateralTheory.E LateralTheory.E.Gluing₂

theorem P2M_LateralTheory_E_Gluing__orth_03ec860fb072 {S : Type} [CommRing S] : ∀ (n : ℕ) (ε : Fin n → S), (∀ j, IsIdempotentElem (ε j)) →
    ∃ ε' : Fin n → S, OrthogonalIdempotents ε' ∧ (∀ j, ∃ c, ε' j = ε j * c) ∧
      ∑ j, ε' j = 1 - ∏ j, (1 - ε j) := by sorry

alias «LateralTheory».«E».«Gluing₂».«orth» := P2M_LateralTheory_E_Gluing__orth_03ec860fb072
