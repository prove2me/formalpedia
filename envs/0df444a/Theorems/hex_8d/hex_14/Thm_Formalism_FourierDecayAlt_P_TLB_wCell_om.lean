-- Prove2me | Theorems.hex_8d.hex_14.Thm_Formalism_FourierDecayAlt_P_TLB_wCell_om
-- name    : Formalism.FourierDecayAlt.P.TLB.wCell_om
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:55:29.821882+00:00
-- url     : https://prove2.me/theorems/8d149dc5-9920-5d32-96ca-41dca7a70493
-- title:
--   TLB: w Cell om
-- statement:
--   The TLB construction uses the w Cell om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftClosedUnderOperations.lean#L189-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftClosedUnderOperations.lean#L189-L196

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5a.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportFacts
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_e5.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComposeDifferentialOperators
import Definitions.hex_a6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFVpic
import Definitions.hex_0c.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumPairAtStarMul
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLB
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.TLB.wCell_om {Pa : M.Par} (Bs : B.RealPlaceData Pa.k Pa.r Wp Wq) {x : (Fin Pa.r → ℂ) × Q.Mx Pa.k Pa.r}
    (hx : x ∈ Q.DomR Pa.k Pa.r Bs.z Bs.z') :
    Q.wCell Pa.k Pa.r (Fin.last Pa.r) x.1 * x.2 ∈ JF.Om Pa.k Pa.r Bs.z Bs.z' := by sorry
