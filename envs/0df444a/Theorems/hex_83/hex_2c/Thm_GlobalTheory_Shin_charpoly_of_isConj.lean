-- Prove2me | Theorems.hex_83.hex_2c.Thm_GlobalTheory_Shin_charpoly_of_isConj
-- name    : GlobalTheory.Shin.charpoly_of_isConj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:56:32.243125+00:00
-- url     : https://prove2.me/theorems/832cdcb5-fd94-50f2-bd64-10bde23a2f85
-- title:
--   Shin: charpoly of is Conj
-- statement:
--   The Shin construction uses the charpoly of is Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShintaniLiftCharpolyRootPowerSumEqNorm.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShintaniLiftCharpolyRootPowerSumEqNorm.lean#L22-L25

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_7a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EveryElementIsNorm
import Definitions.hex_30.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftCharpolyRootPowerSumEqNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin

theorem GlobalTheory.Shin.charpoly_of_isConj {K : Type} [Field K] {n : ℕ} {a b : GL (Fin n) K} (h : IsConj a b) :
    Matrix.charpoly (a : Matrix (Fin n) (Fin n) K) = Matrix.charpoly (b : Matrix (Fin n) (Fin n) K) := by sorry
