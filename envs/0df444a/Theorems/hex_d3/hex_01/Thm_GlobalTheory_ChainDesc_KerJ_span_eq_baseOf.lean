-- Prove2me | Theorems.hex_d3.hex_01.Thm_GlobalTheory_ChainDesc_KerJ_span_eq_baseOf
-- name    : GlobalTheory.ChainDesc.KerJ.span_eq_baseOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:41:22.377489+00:00
-- url     : https://prove2.me/theorems/d3016d0f-ae82-5971-9324-3fcd40969b74
-- title:
--   Ker J: span eq base Of
-- statement:
--   The Ker J construction uses the span eq base Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackChainCoverUnique.lean#L30-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackChainCoverUnique.lean#L30-L50

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_e8.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPullbackEqZeroIff
import Definitions.hex_05.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRelationLatticeNonzerodivisorStatement
import Definitions.hex_c0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleSectionsFiniteProjectiveStatement
import Definitions.hex_e7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverUnique
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
set_option autoImplicit false
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.KerJ

theorem GlobalTheory.ChainDesc.KerJ.span_eq_baseOf {A R P : Type} [CommRing A] [CommRing R] (φ : A →+* R) {h : ℕ} {π : A} (κ : P → (Fin h → A))
    (S : P → Prop) (hS : ∀ x, S x ↔ κ x ∈ baseOf π h) (hκ : ∀ y ∈ baseOf π h, ∃ x, κ x = y) :
    Submodule.span R {z | ∃ x₀ : P, S x₀ ∧ z = piMap φ (Fin h) (κ x₀)} = baseOf (φ π) h := by sorry
