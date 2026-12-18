-- Prove2me | Theorems.hex_82.hex_ed.Thm_P2M_GlobalTheory_ChainPts_Examples__isExt_of_isExtA_8327c56c3ad4
-- name    : P2M_GlobalTheory_ChainPts_Examples__isExt_of_isExtA_8327c56c3ad4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:14:42.611866+00:00
-- url     : https://prove2.me/theorems/82ede1a5-20d9-54bf-9c06-efb3c0ad948c
-- title:
--   P2 M Global Theory Chain Pts Examples  is Ext of is Ext A 8327c56c3ad4: P2 M Global Theory Chain Pts Examples  is Ext of is Ext A 8327c56c3ad4
-- statement:
--   The P2 M Global Theory Chain Pts Examples  is Ext of is Ext A 8327c56c3ad4 construction uses the P2 M Global Theory Chain Pts Examples  is Ext of is Ext A 8327c56c3ad4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L291-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L291-L296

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

theorem P2M_GlobalTheory_ChainPts_Examples__isExt_of_isExtA_8327c56c3ad4 {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type}
    [CommRing Λ] {P₁ P₂ P₃ : EPres B Λ} (h : IsExtA P₁.mod P₂.mod P₃.mod) :
    IsExt P₁.toPres.mod P₂.toPres.mod P₃.toPres.mod := by sorry

alias «GlobalTheory».«ChainPts».«Examples₂».«isExt_of_isExtA» := P2M_GlobalTheory_ChainPts_Examples__isExt_of_isExtA_8327c56c3ad4
