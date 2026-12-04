-- Prove2me | Theorems.hex_86.hex_52.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_GrpMA_borderS2__e090584ef2d4
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_GrpMA_borderS2__e090584ef2d4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:56:04.496338+00:00
-- url     : https://prove2.me/theorems/8652efb7-3392-5f5d-a725-8be4df5c8c35
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Grp MA border S2  e090584ef2d4: P2 M Formalism Fourier Decay Alt P Cut MP Grp MA border S2  e090584ef2d4
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Grp MA border S2  e090584ef2d4 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Grp MA border S2  e090584ef2d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMStepA.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpMStepA.lean#L31-L36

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

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_GrpMA_borderS2__e090584ef2d4 {A : Type} [Ring A] [Algebra ℂ A] {n m : ℕ} (E : Fin n → Fin n → A) (hE : GlRel E) (es : Fin n)
    (v v' : Fin m → Fin n) (hv : ∀ j, v j ≠ es) (hv' : ∀ j, v' j ≠ es) (u : ℂ) :
    qminor E (bS v es) (bS v' es) u = Tm E (u - (m : ℂ)) es es * qminor E v v' u -
      ∑ w : Fin m, ∑ x : Fin m, (((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ) : A) *
        (E es (v' x) * qminor E (v ∘ skip1 w) (v' ∘ skip1 x) u * E (v w) es) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«GrpMA».«borderS2'» := P2M_Formalism_FourierDecayAlt_P_CutMP_GrpMA_borderS2__e090584ef2d4
