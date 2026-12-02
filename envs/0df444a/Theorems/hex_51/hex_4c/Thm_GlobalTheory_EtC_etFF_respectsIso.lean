-- Prove2me | Theorems.hex_51.hex_4c.Thm_GlobalTheory_EtC_etFF_respectsIso
-- name    : GlobalTheory.EtC.etFF_respectsIso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:24:55.759819+00:00
-- url     : https://prove2.me/theorems/514cd1c0-6d58-59b2-97c9-ecc2920ba3b5
-- title:
--   Et C: et FF respects Iso
-- statement:
--   The Et C construction uses the et FF respects Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleFaithfullyFlatRingHomBasicProperties.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleFaithfullyFlatRingHomBasicProperties.lean#L37-L40

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_21.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleFaithfullyFlatRingHomBasicProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.etFF_respectsIso : EtFF.RespectsIso := by sorry
