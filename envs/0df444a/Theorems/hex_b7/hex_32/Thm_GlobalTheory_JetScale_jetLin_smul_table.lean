-- Prove2me | Theorems.hex_b7.hex_32.Thm_GlobalTheory_JetScale_jetLin_smul_table
-- name    : GlobalTheory.JetScale.jetLin_smul_table
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:10:37.307902+00:00
-- url     : https://prove2.me/theorems/b732fa1e-b9a1-5d6b-89fc-3afb68efe9f1
-- title:
--   Jet Scale: jet Lin smul table
-- statement:
--   The Jet Scale construction uses the jet Lin smul table property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaJetMapWeightedTableScale.lean#L82-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaJetMapWeightedTableScale.lean#L82-L89

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_d3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaJetMapWeightedTableScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.JetScale
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.JetScale.jetLin_smul_table (u : ℂ) (J : (DVar ι a b →₀ ℕ) → ℂ) (Q : MvPolynomial ((ι × Fin b × Fin b) ⊕ DVar ι a b) ℂ) :
    jetLin (fun m => u * J m) Q = u • jetLin J Q := by sorry
