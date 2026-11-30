-- Prove2me | Theorems.hex_88.hex_d7.Thm_GlobalTheory_T_exists_conj_of_trace_eq_residually_absIrreducible_DVR
-- name    : GlobalTheory.T.exists_conj_of_trace_eq_residually_absIrreducible_DVR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:23:36.045516+00:00
-- url     : https://prove2.me/theorems/88d75a7b-2767-50a1-a259-de49216cbbd5
-- title:
--   T: exists conj of trace eq residually abs Irreducible DVR
-- statement:
--   The T construction uses the exists conj of trace eq residually abs Irreducible DVR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsConjOfTraceEqResiduallyAbsIrreducibleDVRStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsConjOfTraceEqResiduallyAbsIrreducibleDVRStatement.lean#L5-L6

import Mathlib
import Definitions.hex_78.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsConjOfTraceEqResiduallyAbsIrreducibleDVR
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_89.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsConjOfTraceEqResiduallyAbsIrreducibleDVRStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_conj_of_trace_eq_residually_absIrreducible_DVR : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Γ : Type) [Group Γ] (a : ℕ) (ρ ρ' : Γ →* GL (Fin a) O), Formalism.MainNotions.N.AbsIrrSub (Formalism.MainNotions.N.mapRep (IsLocalRing.residue O) ρ) ⊤ → (∀ g, ((ρ g : GL (Fin a) O) : Matrix (Fin a) (Fin a) O).trace = ((ρ' g : GL (Fin a) O) : Matrix (Fin a) (Fin a) O).trace) → ∃ U : GL (Fin a) O, ∀ g, ρ' g * U = U * ρ g := by sorry
