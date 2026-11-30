-- Prove2me | Theorems.hex_aa.hex_ca.Thm_GlobalTheory_dualNumber_deformation_extends_away
-- name    : GlobalTheory.dualNumber_deformation_extends_away
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:20:19.215879+00:00
-- url     : https://prove2.me/theorems/aaca80bb-2136-5cfc-87cc-62cafcfe46d3
-- title:
--   Global Theory: dual Number deformation extends away
-- statement:
--   The Global Theory construction uses the dual Number deformation extends away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberDeformationExtendsAway.lean#L14-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualNumberDeformationExtendsAway.lean#L14-L36

import Mathlib
import Definitions.hex_ea.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberDeformationExtendsAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.dualNumber_deformation_extends_away :
    ∀ {S S' : Type} [CommRing S] [CommRing S'] [Algebra S S'] (g : S) [IsLocalization.Away g S']
      (d : S →+* DualNumber S), (∀ s, (d s).fst = s) →
      ∃ d' : S' →+* DualNumber S', (∀ s, (d' s).fst = s) ∧
        ∀ s, (d' (algebraMap S S' s)).snd = algebraMap S S' (d s).snd := by sorry
