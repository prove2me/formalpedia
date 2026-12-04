-- Prove2me | Theorems.hex_b4.hex_46.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_eqv_of_FFl
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.eqv_of_FFl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:11:57.633378+00:00
-- url     : https://prove2.me/theorems/b446faab-9e87-5bd0-af72-d00ed4a057ae
-- title:
--   SA: eqv of FFl
-- statement:
--   The SA construction uses the eqv of FFl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLExh.lean#L42-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLExh.lean#L42-L109

import Definitions.hex_56.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairL
import Definitions.hex_6a.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfExhaustOfAvgCutoff
import Definitions.hex_6b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellOpenDomain
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_59.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnFibMem
import Definitions.hex_ca.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableLoc
import Definitions.hex_74.hex_9c.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnipotentEquivHolds
import Definitions.hex_bf.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLExh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open Formalism.FourierDecayAlt
open Formalism.REAL Formalism.QuantumDeterminants
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.eqv_of_FFl (D : B.RealPlaceData k r Wp Wq) (X : B.Mat k r → (Wq →L[ℂ] Wp))
    (hX : X ∈ Q.FFl k r D.z D.z' D.π D.π' 0 (Q.OmPlus k r D.z D.z'))
    {p : B.SS k r} (hp : D.inSS p) {y : B.Mat k r} (hy : y ∈ JF.Om k r D.z D.z') :
    JF.xiP D p • B.rho D p X y = X y := by sorry
