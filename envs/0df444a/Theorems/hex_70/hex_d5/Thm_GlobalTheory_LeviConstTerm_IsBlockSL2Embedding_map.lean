-- Prove2me | Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
-- name    : GlobalTheory.LeviConstTerm.IsBlockSL2Embedding.map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:31:14.266062+00:00
-- url     : https://prove2.me/theorems/70d509bd-c906-5e89-a736-451fb457c201
-- title:
--   Is Block SL2 Embedding: map
-- statement:
--   The Is Block SL2 Embedding construction uses the map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermIntegralLeftInvariant.lean#L102-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermIntegralLeftInvariant.lean#L102-L103

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermIntegralLeftInvariant
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.LeviConstTerm
variable {R : Type} [CommRing R] {a r : ℕ}

theorem GlobalTheory.LeviConstTerm.IsBlockSL2Embedding.map {S : Type} [CommRing S] (φ : R →+* S) {m : Matrix (Fin a) (Fin a) R} (hm : IsBlockSL2Embedding r m) :
    IsBlockSL2Embedding r (m.map φ) := by sorry
