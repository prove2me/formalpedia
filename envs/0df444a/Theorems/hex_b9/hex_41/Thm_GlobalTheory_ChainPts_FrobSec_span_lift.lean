-- Prove2me | Theorems.hex_b9.hex_41.Thm_GlobalTheory_ChainPts_FrobSec_span_lift
-- name    : GlobalTheory.ChainPts.FrobSec.span_lift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:20:31.460413+00:00
-- url     : https://prove2.me/theorems/b9416966-76e2-5a4b-afd4-b3d9b36ef42d
-- title:
--   Frob Sec: span lift
-- statement:
--   The Frob Sec construction uses the span lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFrobLinSig.lean#L29-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFrobLinSig.lean#L29-L41

import Mathlib
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_14.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobLinSig
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.FrobSec
variable {A T M N : Type} [CommRing A] [CommRing T] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module T N]

theorem GlobalTheory.ChainPts.FrobSec.span_lift [Algebra A T] [Module A N] [IsScalarTower A T N] (l : M →ₗ[A] N) (hl : IsBaseChange T l) :
    Submodule.span T (Set.range l) = ⊤ ∧ ∀ (P : Type) [AddCommGroup P] [Module T P] (τ : M →+ P),
      (∀ (a : A) (x : M), τ (a • x) = algebraMap A T a • τ x) → ∃ g : N →ₗ[T] P, ∀ x, g (l x) = τ x := by sorry
