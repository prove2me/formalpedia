-- Prove2me | Theorems.hex_82.hex_f8.Thm_P2M_GlobalTheory_ChainPts_Examples__additive_frobFun_c1f03151c93a
-- name    : P2M_GlobalTheory_ChainPts_Examples__additive_frobFun_c1f03151c93a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:12:27.833765+00:00
-- url     : https://prove2.me/theorems/82f81131-d441-5fbe-9463-2f626c51de13
-- title:
--   P2 M Global Theory Chain Pts Examples  additive frob Fun c1f03151c93a: P2 M Global Theory Chain Pts Examples  additive frob Fun c1f03151c93a
-- statement:
--   The P2 M Global Theory Chain Pts Examples  additive frob Fun c1f03151c93a construction uses the P2 M Global Theory Chain Pts Examples  additive frob Fun c1f03151c93a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L129-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L129-L131

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_90.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLengthOneChainIdentityEmbedding
import Definitions.hex_76.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrPowEqPrime
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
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
variable (p : ℕ) [Fact p.Prime]

theorem P2M_GlobalTheory_ChainPts_Examples__additive_frobFun_c1f03151c93a (h : (p : Γ((fibI p B).subscheme, ⊤)) = 0) : (frobFun p h).Additive := by sorry

alias «GlobalTheory».«ChainPts».«Examples₂».«additive_frobFun» := P2M_GlobalTheory_ChainPts_Examples__additive_frobFun_c1f03151c93a
