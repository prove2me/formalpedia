-- Prove2me | Theorems.hex_52.hex_ab.Thm_GlobalTheory_ChainDesc_RhoLocal_mk_mk_eq_iff
-- name    : GlobalTheory.ChainDesc.RhoLocal.mk_mk_eq_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:56:19.317591+00:00
-- url     : https://prove2.me/theorems/52ab0095-406f-5260-b9a5-f4fe2e50a68f
-- title:
--   Rho Local: mk mk eq iff
-- statement:
--   The Rho Local construction uses the mk mk eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackChainCoverExact.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackChainCoverExact.lean#L42-L46

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_6b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulMemOfMemSpanImage
import Definitions.hex_35.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverExact
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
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

theorem GlobalTheory.ChainDesc.RhoLocal.mk_mk_eq_iff (C : RChain p A h o π γ Lie Om) (y y' : C.L 0) :
    (Submodule.Quotient.mk (Submodule.Quotient.mk y) : Qt (C.L 0) (baseOf π h) ⧸ LinearMap.range C.j) =
      Submodule.Quotient.mk (Submodule.Quotient.mk y') ↔ y.1 - y'.1 ∈ imJ C := by sorry
