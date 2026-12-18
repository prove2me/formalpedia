-- Prove2me | Theorems.hex_88.hex_24.Thm_GlobalTheory_ChainPts_SummandNorm_repr_map_eq_sum
-- name    : GlobalTheory.ChainPts.SummandNorm.repr_map_eq_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:13:39.980253+00:00
-- url     : https://prove2.me/theorems/882420d4-c4b5-59ad-aaea-e8f88ee740fb
-- title:
--   Summand Norm: repr map eq sum
-- statement:
--   The Summand Norm construction uses the repr map eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRelRight.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRelRight.lean#L19-L23

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_88.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UltrametricCoefficientBound
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelRight
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ChainPts
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.Twist (resM resM_resM app_resM)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SummandNorm
open GlobalTheory.VB (IsFrame)
open GlobalTheory.ChainPts.FrameNorm

theorem GlobalTheory.ChainPts.SummandNorm.repr_map_eq_sum {R M N ι κ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Fintype ι] (b : Module.Basis ι R M) (b' : Module.Basis κ R N) (φ : M →ₗ[R] N) (u : M) (m : κ) :
    b'.repr (φ u) m = ∑ l, b.repr u l * b'.repr (φ (b l)) m := by sorry
