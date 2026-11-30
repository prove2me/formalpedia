-- Prove2me | Theorems.hex_53.hex_27.Thm_GlobalTheory_AzumayaResidue_isSimpleRing_of_isAzumaya
-- name    : GlobalTheory.AzumayaResidue.isSimpleRing_of_isAzumaya
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:28:59.061573+00:00
-- url     : https://prove2.me/theorems/5327c05a-9189-4982-b3bb-de0add02c195
-- title:
--   Azumaya Residue: is Simple Ring of is Azumaya
-- statement:
--   The Azumaya Residue construction uses the is Simple Ring of is Azumaya property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsResidueIdempotent.lean#L9-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsResidueIdempotent.lean#L9-L41

import Mathlib
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaBaseChange
import Definitions.hex_cd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneTmulEq
import Definitions.hex_9d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
open GlobalTheory GlobalTheory.AzumayaResidue

theorem GlobalTheory.AzumayaResidue.isSimpleRing_of_isAzumaya (k B : Type) [Field k] [Ring B] [Algebra k B]
    [IsAzumaya k B] [Nontrivial B] : IsSimpleRing B := by sorry
