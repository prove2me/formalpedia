-- Prove2me | Theorems.hex_7e.hex_41.Thm_Formalism_FourierDecayAlt_P_CutMP_GrpMA_quantum_minor_border_expansion
-- name    : Formalism.FourierDecayAlt.P.CutMP.GrpMA.quantum_minor_border_expansion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:31.078787+00:00
-- url     : https://prove2.me/theorems/7e41d5c1-4c4a-58a8-a201-4f50b3b71f13
-- title:
--   Grp MA: quantum minor border expansion
-- statement:
--   The Grp MA construction uses the quantum minor border expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMStepA.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMStepA.lean#L14-L29

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_09.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMStepA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.GrpMA
open Formalism.FourierDecayAlt.P.Qx6

theorem Formalism.FourierDecayAlt.P.CutMP.GrpMA.quantum_minor_border_expansion {A : Type} [Ring A] [Algebra ℂ A] {n m : ℕ} (E : Fin n → Fin n → A) (hE : GlRel E) (es : Fin n)
    (v v' : Fin m → Fin n) (hv : ∀ j, v j ≠ es) (hv' : ∀ j, v' j ≠ es) (u : ℂ) :
    qminor E (bS v es) (bS v' es) u = qminor E v v' u * Tm E (u - (m : ℂ)) es es -
      ∑ w : Fin m, ∑ x : Fin m, (((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ) : A) *
        (E es (v' x) * qminor E (v ∘ skip1 w) (v' ∘ skip1 x) u * E (v w) es) := by sorry
