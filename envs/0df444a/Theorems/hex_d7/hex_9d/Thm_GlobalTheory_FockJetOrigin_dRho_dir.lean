-- Prove2me | Theorems.hex_d7.hex_9d.Thm_GlobalTheory_FockJetOrigin_dRho_dir
-- name    : GlobalTheory.FockJetOrigin.dRho_dir
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:55:49.972184+00:00
-- url     : https://prove2.me/theorems/d79db9d2-f076-522d-b4cf-1dbc09eec5b4
-- title:
--   Fock Jet Origin: d Rho dir
-- statement:
--   The Fock Jet Origin construction uses the d Rho dir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockJetGaussianEntireOriginGridFrames.lean#L260-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockJetGaussianEntireOriginGridFrames.lean#L260-L322

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPoint
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_fb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FoldrHolDEqIteratedFDeriv
import Definitions.hex_3e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPureTensorAtOriginEqThetaSeries
import Definitions.hex_2a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsOfThetaDatumInjective
import Definitions.hex_7d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJetGaussianEntireOriginGridFrames
import Theorems.hex_a4.hex_c5.Thm_GlobalTheory_VacUnique_omO_apply
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockJetOrigin
open scoped ComplexConjugate ComplexOrder
open GlobalTheory.VacUnique (hAt omAt omO omO_apply)
variable {D : D7}
variable (θ : InfFam D) {S T : HSp D} (BS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ)
  (BT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ)
variable {BS BT}
variable (hS : ∀ τ, (BS τ)ᴴ * gramAt D S τ * BS τ = 1) (hT : ∀ τ, (BT τ)ᴴ * gramAt D T τ * BT τ = 1)
include hS hT

theorem GlobalTheory.FockJetOrigin.dRho_dir {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ)
    {G : WO S T → ℂ} {Φ : Formalism.MainNotions.TaylorLogMetric.VC D S.rank T.rank → ℂ} (hΦ : Differentiable ℝ Φ)
    (hG : ∀ w : WO S T, w.map (finPart D) = 0 → G w = gs (zc θ BS BT w) * Φ (zc θ BS BT w))
    (v : FVar D T.rank S.rank) (α : ℂ) (w : WO S T) (hw : w.map (finPart D) = 0) :
    dRho (heisO ψ S T) θ v.1 (α • unitMap (BS v.1) (BT v.1) v.2.1 v.2.2) G w =
      gs (zc θ BS BT w) *
        ((-(Real.pi * Complex.I) *
              ((2 * (tauE D v.1 D.host.xi0 * (starRingEnd ℂ α * zc θ BS BT w v.1 v.2.1 v.2.2)).re : ℝ) : ℂ) +
            -((Real.pi * Formalism.L2.Pj.xiR D : ℝ) : ℂ) *
              ((2 * (starRingEnd ℂ α * zc θ BS BT w v.1 v.2.1 v.2.2).re : ℝ) : ℂ)) * Φ (zc θ BS BT w) +
          fderiv ℝ Φ (zc θ BS BT w) (α • Formalism.MainNotions.TaylorLogMetric.coordV D v)) := by sorry
