-- Prove2me | Theorems.hex_6a.hex_15.Thm_Formalism_FourierDecayAlt_P_CutBP_LimitNormalForms_trJB_of_res
-- name    : Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.trJB_of_res
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:15:56.997028+00:00
-- url     : https://prove2.me/theorems/6a15dc39-f143-5314-bb19-c16ae23ead7b
-- title:
--   Limit Normal Forms: tr JB of res
-- statement:
--   The Limit Normal Forms construction uses the tr JB of res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/HatCap.lean#L27-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/HatCap.lean#L27-L40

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

theorem Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.trJB_of_res (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π') (e : M.Ty P → ℂ → (Wq →L[ℂ] Wp))
    (J : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (F : Q.Fn P.k P.r (Wq →L[ℂ] Wp))
    (h : ∀ c ∈ OmX P.r, ∀ g ∈ Q.Glev P.k P.r (Fin.last P.r), Q.wCell P.k P.r (Fin.last P.r) c * g ∈ Gauge.OmB Bs →
      Q.resG P.k P.r (Fin.last P.r) J c g = F c g) :
    Gauge.trJB P Bs e J = Gauge.VLem.trR P Bs.μsec e F := by sorry
