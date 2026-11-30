-- Prove2me | Theorems.hex_ae.hex_cf.Thm_GlobalTheory_T_integralAdele_congr_zero_of_residues_squarefree
-- name    : GlobalTheory.T.integralAdele_congr_zero_of_residues_squarefree
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:19.098055+00:00
-- url     : https://prove2.me/theorems/aecf8bdf-d979-5be1-a4cf-9464fc087666
-- title:
--   T: integral Adele congr zero of residues squarefree
-- statement:
--   The T construction uses the integral Adele congr zero of residues squarefree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralAdeleCongrZeroOfResiduesSquarefreeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralAdeleCongrZeroOfResiduesSquarefreeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_97.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralAdeleCongrZeroOfResiduesSquarefree
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_e3.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralAdeleCongrZeroOfResiduesSquarefreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integralAdele_congr_zero_of_residues_squarefree : ∀ (I : AutInst) (g : ℕ), g ≠ 0 → (∀ Q : Pl I.E, (g : 𝓞 I.E) ∈ Q.asIdeal → (g : 𝓞 I.E) ∉ Q.asIdeal ^ 2) → ∀ s : Formalism.L2.Herm.intAf I.F I.E, (∀ Q : Pl I.E, (g : 𝓞 I.E) ∈ Q.asIdeal → resS I.F Q s = 0) → ZMod' I g s := by sorry
