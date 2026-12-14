-- Prove2me | Theorems.hex_90.hex_ac.Thm_GlobalTheory_DescRank_disjoint_desc
-- name    : GlobalTheory.DescRank.disjoint_desc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:12:12.959681+00:00
-- url     : https://prove2.me/theorems/90ac3aa0-ff41-58c8-9887-5c93210028cf
-- title:
--   Desc Rank: disjoint desc
-- statement:
--   The Desc Rank construction uses the disjoint desc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraicEndomorphismCorankDeRham.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraicEndomorphismCorankDeRham.lean#L56-L63

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_ff.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicEndomorphismCorankDeRham
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DescRank
open TensorProduct
variable {K L : Type} [Field K] [Field L] [Algebra K L] {P P' : Type*} [AddCommGroup P] [Module K P]
  [AddCommGroup P'] [Module L P'] (mp : P →ₛₗ[algebraMap K L] P') (hbc : Function.Bijective (liftSemi mp))
include hbc
variable (g₀ : P →ₗ[K] P) (g : P' →ₗ[L] P') (hg : ∀ c, g (mp c) = mp (g₀ c))
include hg

theorem GlobalTheory.DescRank.disjoint_desc (h : Disjoint (LinearMap.ker g.dualMap) (LinearMap.range g.dualMap)) :
    Disjoint (LinearMap.ker g₀.dualMap) (LinearMap.range g₀.dualMap) := by sorry
