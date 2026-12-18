-- Prove2me | Theorems.hex_8d.hex_97.Thm_GlobalTheory_ChainDesc_RhoLocal_imJ_le
-- name    : GlobalTheory.ChainDesc.RhoLocal.imJ_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T01:00:25.352345+00:00
-- url     : https://prove2.me/theorems/8d970531-eb8d-5c90-8a25-ac2373addf9f
-- title:
--   Rho Local: im J le
-- statement:
--   The Rho Local construction uses the im J le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackChainCoverExact.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackChainCoverExact.lean#L48-L58

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_6b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulMemOfMemSpanImage
import Definitions.hex_35.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverExact
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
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

theorem GlobalTheory.ChainDesc.RhoLocal.imJ_le (C : RChain p A h o π γ Lie Om) (S : Submodule A (Fin h → A)) (hb : baseOf π h ≤ S) (G : Set Lie)
    (hG : Submodule.span A G = ⊤) (k : ∀ s ∈ G, ∃ y : C.L 0, C.j s = Submodule.Quotient.mk y ∧ y.1 ∈ S) : imJ C ≤ S := by sorry
