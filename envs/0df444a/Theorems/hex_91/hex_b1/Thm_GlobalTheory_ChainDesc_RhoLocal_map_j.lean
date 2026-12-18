-- Prove2me | Theorems.hex_91.hex_b1.Thm_GlobalTheory_ChainDesc_RhoLocal_map_j
-- name    : GlobalTheory.ChainDesc.RhoLocal.map_j
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:58:27.576347+00:00
-- url     : https://prove2.me/theorems/91b1ce9d-b24e-5ac5-9125-38361aa27c25
-- title:
--   Rho Local: map j
-- statement:
--   The Rho Local construction uses the map j property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackChainCoverExact.lean#L83-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackChainCoverExact.lean#L83-L87

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_6b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulMemOfMemSpanImage
import Definitions.hex_35.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverExact
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_0a.hex_29.Thm_GlobalTheory_Published_ComplexMultiplicationJSt_map_j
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
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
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
open GlobalTheory GlobalTheory.ChainDesc GlobalTheory.ChainDesc.RhoLocal
variable {A A' : Type} [CommRing A] [CommRing A'] {p h o : ℕ} {π : A} {γ : ℕ → A} {Lie Om : Type} [AddCommGroup Lie]
  [Module A Lie] [AddCommGroup Om] [Module A Om]
variable {π' : A'} {γ' : ℕ → A'} {Lie' Om' : Type} [AddCommGroup Lie'] [Module A' Lie'] [AddCommGroup Om'] [Module A' Om']
  {C : RChain p A h o π γ Lie Om} {C' : RChain p A' h o π' γ' Lie' Om'} {φ : A →+* A'} {l : Lie → Lie'} {m : Om → Om'}

theorem GlobalTheory.ChainDesc.RhoLocal.map_j (k : C.Map C' φ 1 l m) (s : Lie) (s' : Lie') (hs : l s = s') : ∃ y : C'.L 0,
    C'.j s' = Submodule.Quotient.mk y ∧ y.1 ∈ Submodule.span A' (piMap φ (Fin h) '' (imJ C : Set (Fin h → A))) := by sorry
