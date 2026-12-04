-- Prove2me | Theorems.hex_a9.hex_d6.Thm_GlobalTheory_FockJetOrigin_omO_line
-- name    : GlobalTheory.FockJetOrigin.omO_line
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:52:06.227363+00:00
-- url     : https://prove2.me/theorems/a9d6ee58-b165-5974-b91f-66bb5b313b39
-- title:
--   Fock Jet Origin: om O line
-- statement:
--   The Fock Jet Origin construction uses the om O line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockJetGaussianEntireOriginGridFrames.lean#L222-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockJetGaussianEntireOriginGridFrames.lean#L222-L255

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

theorem GlobalTheory.FockJetOrigin.omO_line (hθ : IsInfFam θ) (v : FVar D T.rank S.rank) (α : ℂ) (t : ℝ) (w : WO S T) :
    omO S T (GlobalTheory.FockCompare.piW θ T S w)
        (GlobalTheory.FockCompare.piW θ T S (lineAt θ v.1 (α • unitMap (BS v.1) (BT v.1) v.2.1 v.2.2) t)) =
      t * (2 * (tauE D v.1 D.host.xi0 * (starRingEnd ℂ α * zc θ BS BT w v.1 v.2.1 v.2.2)).re) := by sorry
