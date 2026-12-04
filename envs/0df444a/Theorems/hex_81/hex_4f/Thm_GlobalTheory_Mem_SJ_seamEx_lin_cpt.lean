-- Prove2me | Theorems.hex_81.hex_4f.Thm_GlobalTheory_Mem_SJ_seamEx_lin_cpt
-- name    : GlobalTheory.Mem.SJ.seamEx_lin_cpt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:24:24.601991+00:00
-- url     : https://prove2.me/theorems/814f5127-31ec-5b3e-a194-2042ccfa340a
-- title:
--   SJ: seam Ex lin cpt
-- statement:
--   The SJ construction uses the seam Ex lin cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SeamExLinCpt.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SeamExLinCpt.lean#L11-L18

import Mathlib
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
import Definitions.hex_d1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeamExLinCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links NumberField GlobalTheory.Mem.SJ
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.SJ

theorem GlobalTheory.Mem.SJ.seamEx_lin_cpt {K E : Type} [Field K] [AddCommGroup E] [Module ℂ E] (σ : K →+* ℂ) {n : ℕ}
    (j : (Fin n → K) →ₛₗ[σ] E) (x : Fin n → K) :
    lin (fun k => j (Pi.single k 1)) (cpt σ x) = j x := by sorry
