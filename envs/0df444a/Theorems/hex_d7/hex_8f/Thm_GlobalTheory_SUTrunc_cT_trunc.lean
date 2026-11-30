-- Prove2me | Theorems.hex_d7.hex_8f.Thm_GlobalTheory_SUTrunc_cT_trunc
-- name    : GlobalTheory.SUTrunc.cT_trunc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:43:26.473656+00:00
-- url     : https://prove2.me/theorems/d78fc20e-e67e-59d9-a126-a3efafeb6760
-- title:
--   SUTrunc: c T trunc
-- statement:
--   The SUTrunc construction uses the c T trunc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureSpecialUnitarySupportedAtPlaces.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureSpecialUnitarySupportedAtPlaces.lean#L28-L34

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureDivMem
import Definitions.hex_e9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSpecialUnitarySupportedAtPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open Filter Topology
open GlobalTheory GlobalTheory.SUTrunc
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {e : R}

theorem GlobalTheory.SUTrunc.cT_trunc (c : R →+* R) (hc : c e = e) (A : Matrix n n R) :
    Formalism.UG.cT c (1 + e • (A - 1)) = 1 + e • (Formalism.UG.cT c A - 1) := by sorry
