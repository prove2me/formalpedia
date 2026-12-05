-- Prove2me | Theorems.hex_b4.hex_39.Thm_GlobalTheory_SteepMult_TLie_factorOp_commutator
-- name    : GlobalTheory.SteepMult.TLie.factorOp_commutator
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:19:51.507564+00:00
-- url     : https://prove2.me/theorems/b439c464-8b8f-5cd1-a8e1-691097f5be26
-- title:
--   TLie: factor Op commutator
-- statement:
--   The TLie construction uses the factor Op commutator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorActionIsLieAction.lean#L84-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorActionIsLieAction.lean#L84-L91

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionIsLieAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.TLie
variable {R S : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.SteepMult.TLie.factorOp_commutator (k : ℕ) (i : Fin k) {Y Z : Mat R S} (hY : IsKC Y) (hZ : IsKC Z) :
    (factorOp k i (Y * Z - Z * Y) : Module.End ℂ ((Fin k → NC R S) → W)) =
      factorOp k i Y * factorOp k i Z - factorOp k i Z * factorOp k i Y := by sorry
