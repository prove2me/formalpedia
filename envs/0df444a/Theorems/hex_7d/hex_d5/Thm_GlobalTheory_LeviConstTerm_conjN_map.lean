-- Prove2me | Theorems.hex_7d.hex_d5.Thm_GlobalTheory_LeviConstTerm_conjN_map
-- name    : GlobalTheory.LeviConstTerm.conjN_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:31:05.978617+00:00
-- url     : https://prove2.me/theorems/7dd58c13-9fef-5917-8c66-504c10a4e17c
-- title:
--   Levi Const Term: conj N map
-- statement:
--   The Levi Const Term construction uses the conj N map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermIntegralLeftInvariant.lean#L95-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermIntegralLeftInvariant.lean#L95-L100

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermIntegralLeftInvariant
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

theorem GlobalTheory.LeviConstTerm.conjN_map {S : Type} [CommRing S] (φ : R →+* S) (m n : Matrix (Fin a) (Fin a) R) (x : BlockIx a r → R) :
    conjN (m.map φ) (n.map φ) (fun p => φ (x p)) = fun p => φ (conjN m n x p) := by sorry
