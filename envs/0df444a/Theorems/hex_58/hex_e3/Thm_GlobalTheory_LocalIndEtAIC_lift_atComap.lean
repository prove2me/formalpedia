-- Prove2me | Theorems.hex_58.hex_e3.Thm_GlobalTheory_LocalIndEtAIC_lift_atComap
-- name    : GlobalTheory.LocalIndEtAIC.lift_atComap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:25:11.881453+00:00
-- url     : https://prove2.me/theorems/58e3ee84-d978-5f21-a78b-9d16b14b5f5d
-- title:
--   Local Ind Et AIC: lift at Comap
-- statement:
--   The Local Ind Et AIC construction uses the lift at Comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDomainMonicRootsOfIsIndEtaleLocal.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDomainMonicRootsOfIsIndEtaleLocal.lean#L10-L16

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_13.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FlatMapMaximalIdealIsSeparable
import Definitions.hex_4a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDomainMonicRootsOfIsIndEtaleLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
open GlobalTheory GlobalTheory.LocalIndEtAIC
open Polynomial IsLocalRing

theorem GlobalTheory.LocalIndEtAIC.lift_atComap {W O : Type} [CommRing W] [CommRing O] [IsLocalRing O] (v : W →+* O) :
    ∃ φ : Localization.AtPrime ((maximalIdeal O).comap v) →+* O,
      ∀ w, φ (algebraMap W _ w) = v w := by sorry
