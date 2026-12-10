-- Prove2me | Theorems.hex_a1.hex_0f.Thm_GlobalTheory_PtExt_diagSum_cobOne_eq_zero
-- name    : GlobalTheory.PtExt.diagSum_cobOne_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T10:54:57.284347+00:00
-- url     : https://prove2.me/theorems/a10f25f9-f814-530d-a308-997f09709e9f
-- title:
--   Pt Ext: diag Sum cob One eq zero
-- statement:
--   The Pt Ext construction uses the diag Sum cob One eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorLiftMulByNatConvPowerComulEqSucc.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorLiftMulByNatConvPowerComulEqSucc.lean#L49-L52

import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_e4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLiftMulByNatConvPowerComulEqSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.PtExt.diagSum_cobOne_eq_zero : ∀ (p : ℕ)  (R : Type) [CommRing R] (G : PDivGroup p R) (N : ℕ), (p : R) ^ N = 0 → ∀ a : G.A N, diagSum R (G.A N) (p ^ N) (cobOne R (G.A N) a) = 0 := by sorry
