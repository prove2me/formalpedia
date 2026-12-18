-- Prove2me | Theorems.hex_99.hex_6c.Thm_P2M_GlobalTheory_ChainPts_Examples__isExtA_mul_9d573decf704
-- name    : P2M_GlobalTheory_ChainPts_Examples__isExtA_mul_9d573decf704
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:16:59.27596+00:00
-- url     : https://prove2.me/theorems/996c4180-2cf3-5840-8207-867700365cfb
-- title:
--   P2 M Global Theory Chain Pts Examples  is Ext A mul 9d573decf704: P2 M Global Theory Chain Pts Examples  is Ext A mul 9d573decf704
-- statement:
--   The P2 M Global Theory Chain Pts Examples  is Ext A mul 9d573decf704 construction uses the P2 M Global Theory Chain Pts Examples  is Ext A mul 9d573decf704 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L171-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L171-L176

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_90.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLengthOneChainIdentityEmbedding
import Definitions.hex_76.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrPowEqPrime
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory GlobalTheory.ChainPts
open GlobalTheory.ChainPts.Examples₂
open GlobalTheory.MixedLocalChains.ChainOne
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Λ : Type} [CommRing Λ] (χ : Λ →+* ℤ)

theorem P2M_GlobalTheory_ChainPts_Examples__isExtA_mul_9d573decf704 {a b c : O} (hb : b ≠ 0) (h : b * a = c) :
    IsExtA (cokernel (smulA (sA χ O) (cst O a))) (cokernel (smulA (sA χ O) (cst O c))) (cokernel (smulA (sA χ O) (cst O b))) := by sorry

alias «GlobalTheory».«ChainPts».«Examples₂».«isExtA_mul» := P2M_GlobalTheory_ChainPts_Examples__isExtA_mul_9d573decf704
