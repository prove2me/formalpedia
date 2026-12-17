-- Prove2me | Theorems.hex_b2.hex_5d.Thm_GlobalTheory_HalfGeo_PowFam_dual_pow
-- name    : GlobalTheory.HalfGeo.PowFam.dual_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:57:51.08685+00:00
-- url     : https://prove2.me/theorems/b25d88bd-3ce6-5f47-bd04-8652cd060c10
-- title:
--   Pow Fam: dual pow
-- statement:
--   The Pow Fam construction uses the dual pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullResult.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullResult.lean#L21-L30

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_16.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDlogUniqueModuloP
import Definitions.hex_b6.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniqueIntegralLiftNormPInverse
import Definitions.hex_bc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullResult
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.HalfGeo GlobalTheory.HalfGeo.PowFam
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.HalfGeo.PowFam.dual_pow {R : Type} [CommRing R] (u : DualNumber R) (hu : u.fst = 1) (k : ℕ) :
    (u ^ k).fst = 1 ∧ (u ^ k).snd = (k : R) * u.snd := by sorry
