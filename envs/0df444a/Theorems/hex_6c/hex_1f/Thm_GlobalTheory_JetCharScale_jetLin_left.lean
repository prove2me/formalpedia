-- Prove2me | Theorems.hex_6c.hex_1f.Thm_GlobalTheory_JetCharScale_jetLin_left
-- name    : GlobalTheory.JetCharScale.jetLin_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:10:43.814478+00:00
-- url     : https://prove2.me/theorems/6c1f0543-222e-5d6f-b55f-f7e77724370d
-- title:
--   Jet Char Scale: jet Lin left
-- statement:
--   The Jet Char Scale construction uses the jet Lin left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetOperatorCharacterScaledTable.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetOperatorCharacterScaledTable.lean#L57-L66

import Mathlib
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_3e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorCharacterScaledTable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.JetCharScale
variable {K : Type} [Field K]
variable {ι : Type} {a b : ℕ}
variable [Fintype ι]

theorem GlobalTheory.JetCharScale.jetLin_left (J : (DVar ι a b →₀ ℕ) → K) (w : ι → K)
    (Q : MvPolynomial ((ι × Fin b × Fin b) ⊕ DVar ι a b) K) :
    jetLin J (scaleVar (Sum.elim (fun v => w v.1) fun _ => 1) Q) = scaleVar (fun v => w v.1) (jetLin J Q) := by sorry
