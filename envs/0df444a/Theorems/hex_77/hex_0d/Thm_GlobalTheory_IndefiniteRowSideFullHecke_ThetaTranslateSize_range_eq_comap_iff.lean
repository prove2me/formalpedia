-- Prove2me | Theorems.hex_77.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaTranslateSize_range_eq_comap_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ThetaTranslateSize.range_eq_comap_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:04:58.30515+00:00
-- url     : https://prove2.me/theorems/770d6526-cd6f-5bfa-84bc-e296b2eb3f1e
-- title:
--   Theta Translate Size: range eq comap iff
-- statement:
--   The Theta Translate Size construction uses the range eq comap iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ThetaTranslateRangeGap.lean#L45-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ThetaTranslateRangeGap.lean#L45-L55

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_af.hex_6d.Def_Formalism_LocalRingCardinality_NFLeTwoMulTSq
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ThetaTranslateSize
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.IndefiniteRowSideFullHecke.ThetaTranslateSize.range_eq_comap_iff {X H M : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup H] [Module ℂ H] [AddCommGroup M]
    [Module ℂ M] (e : H →ₗ[ℂ] M) (f : X →ₗ[ℂ] H) (p : X →ₗ[ℂ] M) (U : Submodule ℂ M) (hinj : Function.Injective e)
    (hle : U ≤ LinearMap.range e) (hc : ∀ x, e (f x) = p x) :
    LinearMap.range f = U.comap e ↔ LinearMap.range p = U := by sorry
