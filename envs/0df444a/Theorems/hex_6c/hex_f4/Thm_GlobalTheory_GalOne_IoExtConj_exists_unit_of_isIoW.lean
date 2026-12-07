-- Prove2me | Theorems.hex_6c.hex_f4.Thm_GlobalTheory_GalOne_IoExtConj_exists_unit_of_isIoW
-- name    : GlobalTheory.GalOne.IoExtConj.exists_unit_of_isIoW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:34:20.767044+00:00
-- url     : https://prove2.me/theorems/6cf44db7-028b-52a7-b01e-1e47f02c405d
-- title:
--   Io Ext Conj: exists unit of is Io W
-- statement:
--   The Io Ext Conj construction uses the exists unit of is Io W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateWeilRepresentationFifth.lean#L34-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateWeilRepresentationFifth.lean#L34-L66

import Mathlib
import Definitions.hex_d0.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrAtEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_82.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionOfLowSmoothLines
import Definitions.hex_75.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolShapeOfOverK
import Definitions.hex_ae.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtremalVectorsHolomorphicModelUniqueUpToPhaseStatement
import Definitions.hex_45.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingConjugateOscillatorFirst
import Definitions.hex_5d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFockVacuumProperties
import Definitions.hex_f3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientConjugateThetaForm
import Definitions.hex_df.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateWeilRepresentationFifth
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature GlobalTheory.GalLift GlobalTheory.GalOne
open GlobalTheory GlobalTheory.GalOne GlobalTheory.GalOne.IoExtConj
open GlobalTheory.AdTh.IoExtPf
open scoped Classical

theorem GlobalTheory.GalOne.IoExtConj.exists_unit_of_isIoW {D : D7} {V W : HSp D} {S : D.what₂.Tau → SPar} (θ : InfFam D) (M : DSModel W S) (hs : LowSm M)
    (hl : ExtLine M) (c : CoefA V) (ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ))
    (pt : PolF D W.rank V.rank →ₗ[ℂ] (WO V W → ℂ)) (Δ : PolF D W.rank V.rank) (hΔ : pt Δ ≠ 0)
    (hwt : ∀ (τ : D.what₂.Tau) (a : Fin W.rank → ℝ), ω (1, atTau θ W τ ((M.fr τ)⁻¹ *
      Matrix.diagonal (fun j => Complex.exp ((a j : ℂ) * Complex.I)) * M.fr τ)) (pt Δ) =
        Complex.exp (((∑ j, extWt M τ j * a j : ℝ) : ℂ) * Complex.I) • pt Δ)
    (io : LowT M →ₗ[ℂ] c.W →ₗ[ℂ] PolF D W.rank V.rank) (h : IsIoW θ M c ω pt Δ io)
    (v' : ∀ ρ, lowT M ρ) (hv' : IsExtVec M (fun ρ => v' ρ)) :
    ∃ w : c.W, ‖w‖ = 1 ∧ io (PiTensorProduct.tprod ℂ v') w = Δ := by sorry
