-- Prove2me | Theorems.hex_8f.hex_30.Thm_GlobalTheory_SecondKind_fderiv_prodExp
-- name    : GlobalTheory.SecondKind.fderiv_prodExp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:48:11.33539+00:00
-- url     : https://prove2.me/theorems/8f3087c6-5ded-51bc-bc16-141335f4d6b6
-- title:
--   Second Kind: fderiv prod Exp
-- statement:
--   The Second Kind construction uses the fderiv prod Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnInvSetOfSmoothAlongProdExp.lean#L70-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnInvSetOfSmoothAlongProdExp.lean#L70-L96

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_07.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnInvSetOfSmoothAlongProdExp
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped ContDiff
open GlobalTheory GlobalTheory.SecondKind
open GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] {d : ℕ}

theorem GlobalTheory.SecondKind.fderiv_prodExp (y : Lie E d) {k : ℕ} (X : Fin k → Matrix (Fin d) (Fin d) (Cinf E)) (i : Fin k) (c : ℝ) :
    fderiv ℝ (fun t : Fin k → ℝ =>
      toL (Matrix.of y * (List.ofFn fun i => NormedSpace.exp (t i • X i)).prod)) 0 (Pi.single i c) =
      c • toL (Matrix.of y * X i) := by sorry
