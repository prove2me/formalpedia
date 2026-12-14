-- Prove2me | Theorems.hex_bc.hex_3e.Thm_GlobalTheory_KSSymm_dual_smul_comm
-- name    : GlobalTheory.KSSymm.dual_smul_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:27:03.052509+00:00
-- url     : https://prove2.me/theorems/bc3e5f9f-44fa-5a88-bbe3-6c071f080d40
-- title:
--   KSSymm: dual smul comm
-- statement:
--   The KSSymm construction uses the dual smul comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfCoprime.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfCoprime.lean#L13-L17

import Mathlib
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealGeneratedPrimeToL
import Definitions.hex_25.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomIdPow
import Definitions.hex_f7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField TensorProduct GlobalTheory.RealMult
open GlobalTheory GlobalTheory.KSSymm

theorem GlobalTheory.KSSymm.dual_smul_comm {S L : Type*} [CommRing S] [AddCommGroup L] [Module S L] [Module.Invertible S L]
    (ℓ : Module.Dual S L) (x y : L) : ℓ x • y = ℓ y • x := by sorry
