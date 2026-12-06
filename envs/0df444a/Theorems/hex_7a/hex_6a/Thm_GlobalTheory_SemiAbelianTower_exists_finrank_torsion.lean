-- Prove2me | Theorems.hex_7a.hex_6a.Thm_GlobalTheory_SemiAbelianTower_exists_finrank_torsion
-- name    : GlobalTheory.SemiAbelianTower.exists_finrank_torsion
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:06:00.491873+00:00
-- url     : https://prove2.me/theorems/7a6a7d76-feed-5014-a429-9b5e2106b60e
-- title:
--   Semi Abelian Tower: exists finrank torsion
-- statement:
--   The Semi Abelian Tower construction uses the exists finrank torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapDegEqPowMulCard.lean#L143-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapDegEqPowMulCard.lean#L143-L179

import Mathlib
import Definitions.hex_86.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupForPoint
import Definitions.hex_db.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapDegreeEqExpCharPowMulCardKernel
import Definitions.hex_ed.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPullbackPow
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_8e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapDegEqPowMulCard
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
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.ZV GlobalTheory.DegKer
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SemiAbelianTower

theorem GlobalTheory.SemiAbelianTower.exists_finrank_torsion (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] (h0 : (p : K) = 0)
    (G : Over (Sp K)) [GrpObj G] [IsCommMonObj G] [Smooth G.hom] [GeometricallyConnected G.hom]
    (D : TorusExtension G) : ∃ h : ℕ, ∀ (n : ℕ) (S : Type) [CommRing S] [Algebra K S] [Module.Finite K S]
      (y : SpAlg K S ⟶ G), IsPullback y.left (spMap (algebraMap K S)) (mulN G (p ^ n)).left η[G].left →
        Module.finrank K S = p ^ (n * h) := by sorry
