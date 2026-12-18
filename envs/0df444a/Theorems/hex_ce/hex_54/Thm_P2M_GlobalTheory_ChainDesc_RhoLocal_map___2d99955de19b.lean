-- Prove2me | Theorems.hex_ce.hex_54.Thm_P2M_GlobalTheory_ChainDesc_RhoLocal_map___2d99955de19b
-- name    : P2M_GlobalTheory_ChainDesc_RhoLocal_map___2d99955de19b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:59:23.148222+00:00
-- url     : https://prove2.me/theorems/ce549bfc-3405-5b02-bfde-996569d0fbd5
-- title:
--   P2 M Global Theory Chain Desc Rho Local map   2d99955de19b: P2 M Global Theory Chain Desc Rho Local map   2d99955de19b
-- statement:
--   The P2 M Global Theory Chain Desc Rho Local map   2d99955de19b construction uses the P2 M Global Theory Chain Desc Rho Local map   2d99955de19b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackChainCoverExact.lean#L89-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackChainCoverExact.lean#L89-L98

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_6b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulMemOfMemSpanImage
import Definitions.hex_35.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverExact
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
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

theorem P2M_GlobalTheory_ChainDesc_RhoLocal_map___2d99955de19b (k : C.Map C' φ 1 l m) (s : Om) (s' : Om') (hs : m s = s') (y : C.L 0) (y' : C'.L 0)
    (hy : C.ρ s = Submodule.Quotient.mk (Submodule.Quotient.mk y))
    (hy' : C'.ρ s' = Submodule.Quotient.mk (Submodule.Quotient.mk y')) (x : Fin h → A)
    (hx : y'.1 - piMap φ (Fin h) x ∈ imJ C') : piMap φ (Fin h) (y.1 - x) ∈ imJ C' := by sorry

alias «GlobalTheory».«ChainDesc».«RhoLocal».«map_ρ» := P2M_GlobalTheory_ChainDesc_RhoLocal_map___2d99955de19b
