-- Prove2me | Theorems.hex_94.hex_28.Thm_GlobalTheory_RaynaudPDiv_finrank_torsion
-- name    : GlobalTheory.RaynaudPDiv.finrank_torsion
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:04:28.115636+00:00
-- url     : https://prove2.me/theorems/9428f339-6c79-5b7d-9fc9-efb0c1ca05f9
-- title:
--   Raynaud PDiv: finrank torsion
-- statement:
--   The Raynaud PDiv construction uses the finrank torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPdivGroupForPoint.lean#L77-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPdivGroupForPoint.lean#L77-L93

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_bd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackBaseChange
import Definitions.hex_82.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueTangent
import Definitions.hex_1c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyTorusExtensionOfIsGt
import Definitions.hex_90.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusExtensionPointsDivisible
import Definitions.hex_86.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupForPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.KernelNoTorsion
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RaynaudPDiv

theorem GlobalTheory.RaynaudPDiv.finrank_torsion : ∀ (K : Type) [Field K] [IsAlgClosed K] (B : Over (Sp K)) [GrpObj B] [IsCommMonObj B] [Smooth B.hom] (N : ℕ), (N : K) ≠ 0 → ∀ (S : Type) [CommRing S] [Algebra K S] [Module.Finite K S] (y : SpAlg K S ⟶ B), IsPullback y.left (spMap (algebraMap K S)) (mulN B N).left η[B].left → Module.finrank K S = Nat.card {x : 𝟙_ (Over (Sp K)) ⟶ B // x ^ N = 1} ∧ Module.finrank K S ≠ 0 := by sorry
