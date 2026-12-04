-- Prove2me | Theorems.hex_78.hex_56.Thm_GlobalTheory_JetScale_jetLin_scaleCoord
-- name    : GlobalTheory.JetScale.jetLin_scaleCoord
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:10:14.655572+00:00
-- url     : https://prove2.me/theorems/78562a7d-5787-5c22-96bb-cfaa5d37000d
-- title:
--   Jet Scale: jet Lin scale Coord
-- statement:
--   The Jet Scale construction uses the jet Lin scale Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaJetMapWeightedTableScale.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaJetMapWeightedTableScale.lean#L61-L69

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

theorem GlobalTheory.JetScale.jetLin_scaleCoord (c : ι → ℂ) (J : (DVar ι a b →₀ ℕ) → ℂ) (Q : MvPolynomial ((ι × Fin b × Fin b) ⊕ DVar ι a b) ℂ) :
    jetLin J (scaleVar (wCoord c) Q) = scaleVar (fun v : ι × Fin b × Fin b => c v.1) (jetLin J Q) := by sorry
