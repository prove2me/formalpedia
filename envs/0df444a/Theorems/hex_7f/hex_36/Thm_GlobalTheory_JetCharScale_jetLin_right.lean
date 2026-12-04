-- Prove2me | Theorems.hex_7f.hex_36.Thm_GlobalTheory_JetCharScale_jetLin_right
-- name    : GlobalTheory.JetCharScale.jetLin_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:11:12.395484+00:00
-- url     : https://prove2.me/theorems/7f3669a5-f3a9-5c3c-9feb-ccae1f591bd3
-- title:
--   Jet Char Scale: jet Lin right
-- statement:
--   The Jet Char Scale construction uses the jet Lin right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetOperatorCharacterScaledTable.lean#L45-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetOperatorCharacterScaledTable.lean#L45-L55

import Mathlib
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_3e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorCharacterScaledTable
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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

theorem GlobalTheory.JetCharScale.jetLin_right (J : (DVar ι a b →₀ ℕ) → K) (w : ι → K) (c : K)
    (Q : MvPolynomial ((ι × Fin b × Fin b) ⊕ DVar ι a b) K) :
    jetLin (fun m => c * ((m.prod fun v e => w v.1 ^ e) * J m)) Q =
      c • jetLin J (scaleVar (Sum.elim (fun _ => 1) fun k => w k.1) Q) := by sorry
