-- Prove2me | Theorems.hex_64.hex_46.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_trJB_eq_trR
-- name    : Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.trJB_eq_trR
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:16:47.845541+00:00
-- url     : https://prove2.me/theorems/64465922-284c-5b29-a394-c0db1fd2d6dc
-- title:
--   Limit Normal Forms: tr JB eq tr R
-- statement:
--   The Limit Normal Forms construction uses the tr JB eq tr R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/HatCap.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/HatCap.lean#L20-L25

import Definitions.hex_85.hex_0d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatProd
import Definitions.hex_d3.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatOpRFinal
import Definitions.hex_d9.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatBdd
import Definitions.hex_dd.hex_3b.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatCap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSectionVars false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.FourierDecayAlt.P.CutMP
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}

theorem Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.trJB_eq_trR (e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)) (J : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) :
    Gauge.trJB P Bs e J = Gauge.VLem.trR P Bs.μsec e (Q.resG P.k P.r (Fin.last P.r) J) := by sorry
