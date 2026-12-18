-- Prove2me | Theorems.hex_93.hex_5e.Thm_GlobalTheory_ChainPts_SummandNorm_repr_proj
-- name    : GlobalTheory.ChainPts.SummandNorm.repr_proj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:19:40.422489+00:00
-- url     : https://prove2.me/theorems/935e29fb-64bd-58dc-be22-0b71131e58e6
-- title:
--   Summand Norm: repr proj
-- statement:
--   The Summand Norm construction uses the repr proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRelRight.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRelRight.lean#L25-L37

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_88.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UltrametricCoefficientBound
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelRight
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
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

theorem GlobalTheory.ChainPts.SummandNorm.repr_proj {R M N ι κ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (b : Module.Basis ι R M) (b' : Module.Basis κ R N) (φ : M →ₗ[R] N) (σ : κ → ι) (hσ : Function.Injective σ)
    (h : ∀ k, φ (b (σ k)) = b' k) (h0 : ∀ j, j ∉ Set.range σ → φ (b j) = 0) (u : M) (k : κ) :
    b'.repr (φ u) k = b.repr u (σ k) := by sorry
