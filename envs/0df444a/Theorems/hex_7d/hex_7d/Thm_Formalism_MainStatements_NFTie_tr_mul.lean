-- Prove2me | Theorems.hex_7d.hex_7d.Thm_Formalism_MainStatements_NFTie_tr_mul
-- name    : Formalism.MainStatements.NFTie.tr_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:26:46.963397+00:00
-- url     : https://prove2.me/theorems/7d7d1953-7062-57ed-b2b9-bd13731bf690
-- title:
--   NFTie: tr mul
-- statement:
--   The NFTie construction uses the tr mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/NumberFieldModels/TransferGaugeGeneratorZbarInv.lean#L88-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/NumberFieldModels/TransferGaugeGeneratorZbarInv.lean#L88-L103

import Definitions.hex_d6.hex_56.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_NFTieProv
import Definitions.hex_9b.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVsTr
import Definitions.hex_4e.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGTrChain
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_fb.hex_f4.Def_CompanionTheory_AutomorphicTheory_NumberFieldModels_TransferGaugeGeneratorZbarInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
open Formalism Formalism.MainStatements Formalism.MainStatements.NFTie
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)}
variable (hpl : Q.IsPlace P Bs.z Bs.z' Bs.π Bs.π') (hk : 2 ≤ P.k) (he : IsFrameB P Bs e)
include hpl hk he

theorem Formalism.MainStatements.NFTie.tr_mul (T : Module.End ℂ (Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π')) (f : (Fin P.r → ℂ) × Q.Mx P.k P.r → ℂ)
    (hT : ∀ Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π', ∀ x ∈ Q.DomR P.k P.r Bs.z Bs.z',
      (T Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 = f x • (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2)
    (φ : MA.SmQ P.r P.TT)
    (hφ : ∀ q : MA.Qp P.r P.TT, (φ : MA.Qp P.r P.TT → ℂ) q = f (q.1.1, NF.muZ P.k P.r Bs.μsec q.1.2))
    (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') : tr P Bs e (T Φ) = fun ρ => φ * tr P Bs e Φ ρ := by sorry
