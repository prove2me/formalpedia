-- Prove2me | Theorems.hex_bc.hex_fd.Thm_GlobalTheory_ChainPts_SysB_semi_ext
-- name    : GlobalTheory.ChainPts.SysB.semi_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:03:55.149504+00:00
-- url     : https://prove2.me/theorems/bcfd1c5f-c149-5524-ba28-0f7cfb8b26fe
-- title:
--   Sys B: semi ext
-- statement:
--   The Sys B construction uses the semi ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyNoetherianBase.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyNoetherianBase.lean#L46-L52

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_a5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfMaximal
import Definitions.hex_72.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSheafLocalModelBundle
import Definitions.hex_c9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrame
import Definitions.hex_b1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapStatement
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_66.hex_a6.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RangeJSubsetAbLocus
import Definitions.hex_14.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyNoetherianBase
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.GroupBplus (AffOp IsPropG TorsionMap Tors)
open GlobalTheory.RingChain (RChain IsOf)
open GlobalTheory.LineNorm (IsTanBasis)
open GlobalTheory.OmegaHT (crd ToOpen)
open GlobalTheory.PDivGroup (muRoot omegaMap tateMap dualHom dlog)
open GlobalTheory.PerfdLat (PrismData ConstTate eps dualBaseChange bcTate piMap)
open GlobalTheory.Published (CycPerfd)
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB
variable {R A A' M N : Type} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {L P : Type} [AddCommGroup L] [Module A' L] [AddCommGroup P] [Module A' P] {σ : A →+* A'}

theorem GlobalTheory.ChainPts.SysB.semi_ext {Q T : Type} [AddCommGroup Q] [Module A Q] [AddCommGroup T] [Module A' T] (m : A ⊗[R] M →ₛₗ[σ] L)
    (c' : L →ₗ[A'] P) (c : A ⊗[R] M →ₗ[A] Q) (u : Q →ₛₗ[σ] T) (v : T →ₗ[A'] P)
    (h : ∀ s, c' (m (1 ⊗ₜ s)) = v (u (c (1 ⊗ₜ s)))) (w : A ⊗[R] M) : c' (m w) = v (u (c w)) := by sorry
