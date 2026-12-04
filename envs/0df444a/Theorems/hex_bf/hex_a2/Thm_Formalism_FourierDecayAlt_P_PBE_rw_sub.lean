-- Prove2me | Theorems.hex_bf.hex_a2.Thm_Formalism_FourierDecayAlt_P_PBE_rw_sub
-- name    : Formalism.FourierDecayAlt.P.PBE.rw_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:53:20.860406+00:00
-- url     : https://prove2.me/theorems/bfa28ea3-87f7-57cf-881c-9527765a1a55
-- title:
--   PBE: rw sub
-- statement:
--   The PBE construction uses the rw sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplySub.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpApplySub.lean#L18-L31

import Definitions.hex_51.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PosCoreQ
import Definitions.hex_17.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplySub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.PBE.rw_sub (v : List (B.Mat k r)) (hv : ∀ X ∈ v, B.inLie k r X) {F₁ F₂ : B.Mat k r → E}
    (h₁ : B.CkOn ⊤ (B.GV k r) F₁) (h₂ : B.CkOn ⊤ (B.GV k r) F₂) :
    ∀ g ∈ B.GV k r, B.Rw v (fun x => F₁ x - F₂ x) g = B.Rw v F₁ g - B.Rw v F₂ g := by sorry
