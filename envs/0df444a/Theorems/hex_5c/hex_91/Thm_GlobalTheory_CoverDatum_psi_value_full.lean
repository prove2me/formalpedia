-- Prove2me | Theorems.hex_5c.hex_91.Thm_GlobalTheory_CoverDatum_psi_value_full
-- name    : GlobalTheory.CoverDatum.psi_value_full
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:03:51.823619+00:00
-- url     : https://prove2.me/theorems/5c91298b-8867-5637-bf4b-66a72bbc148c
-- title:
--   Cover Datum: psi value full
-- statement:
--   The Cover Datum construction uses the psi value full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfRhoEqZero.lean#L132-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfRhoEqZero.lean#L132-L151

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_1c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseRatAtOfPhaseOne
import Definitions.hex_36.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicLiftEqGeometricClassSumAllTuples
import Definitions.hex_58.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameConstantsOfCharacterisationCore
import Definitions.hex_eb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstUpToCenter
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_b8.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReadsOnlyOmegaFree
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEmbeddingIdealLevel
import Definitions.hex_b2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsometryInGam
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHalfOfSmul
import Definitions.hex_be.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstEqInvChar
import Definitions.hex_17.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfRhoEqZero
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverDatum
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
set_option maxHeartbeats 1000000

theorem GlobalTheory.CoverDatum.psi_value_full {D : D7} (T : Full D) (hT : LawsFull T) (j : ℕ) (hj : InR D j) (n : ℕ) (V : HSp D)
    (hV : T.J.V j T.J.toCore.σ₀ = V) (hr : V.rank = D.R.r) (N : ℕ) (hN : 0 < N)
    (hxN : ∀ h : GA D V, T.xi (Matrix.GeneralLinearGroup.det (finHom V h)) ^ N = 1)
    (hrat : ∀ γ ∈ GQ V, T.xi (Matrix.GeneralLinearGroup.det (finHom V γ)) = 1)
    (ψ : (LaI (T.Q.Xo j) T.Q.c (T.dδ j n) ≃ₗ[𝓞 D.host.E] LaI (T.Q.Xo j) T.Q.c (T.dδ j n)) →* T.Q.c.Fˣ) (hψ : (T.dδ j n).PsiTie ψ)
    (k : LaI (T.Q.Xo j) T.Q.c (T.dδ j n) ≃ₗ[𝓞 D.host.E] LaI (T.Q.Xo j) T.Q.c (T.dδ j n))
    (s : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sim (T.Q.Dw j)) (hs : s.InGam T.Q.l (T.dδ j n).l₂)
    (hk : ∀ a, (Submodule.Quotient.mk (s.f (T.dδ j n).l₂.M a) : LaI (T.Q.Xo j) T.Q.c (T.dδ j n)) = k (Submodule.Quotient.mk a))
    (u : GA D V) (hu : Formalism.L2.Pj.gLat V u = latHat V)
    (hlift : ∀ a, ∃ w ∈ latGHat V 1, (finHom V u).1.mulVec (finVec V
      ((LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ T.J.iota j) a)) =
      finVec V ((LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast hr) ∘ₗ T.J.iota j) (s.f (T.dδ j n).l₂.M a)) +
        (T.dδ j n).l₂.M • w) :
    (((ψ k : T.Q.c.Fˣ) : T.Q.c.F) : ℂ) = (T.xi (Matrix.GeneralLinearGroup.det (finHom V u)) : ℂˣ) := by sorry
