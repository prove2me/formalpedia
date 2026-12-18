-- Prove2me | Theorems.hex_8f.hex_b7.Thm_P2M_GlobalTheory_ChainPts_Examples__Sc_coker_8464fa65e1eb
-- name    : P2M_GlobalTheory_ChainPts_Examples__Sc_coker_8464fa65e1eb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:11:19.861526+00:00
-- url     : https://prove2.me/theorems/8fb7ed8a-31a9-5805-a305-a0fd6e170e19
-- title:
--   P2 M Global Theory Chain Pts Examples  Sc coker 8464fa65e1eb: P2 M Global Theory Chain Pts Examples  Sc coker 8464fa65e1eb
-- statement:
--   The P2 M Global Theory Chain Pts Examples  Sc coker 8464fa65e1eb construction uses the P2 M Global Theory Chain Pts Examples  Sc coker 8464fa65e1eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L121-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L121-L125

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_90.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLengthOneChainIdentityEmbedding
import Definitions.hex_76.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrPowEqPrime
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Theorems.hex_62.hex_b1.Thm_GlobalTheory_IsHilbertPoly_coker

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ]
  (χ : Λ →+* ℤ)
variable {χ}

theorem P2M_GlobalTheory_ChainPts_Examples__Sc_coker_8464fa65e1eb {M N : AM B Λ} (f : M ⟶ N) (hN : Sc χ N) : Sc χ (cokernel f) := by sorry

alias «GlobalTheory».«ChainPts».«Examples₂».«Sc».«coker» := P2M_GlobalTheory_ChainPts_Examples__Sc_coker_8464fa65e1eb
