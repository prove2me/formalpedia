-- Prove2me | Theorems.hex_54.hex_06.Thm_GlobalTheory_HeckeAmple_relAmple_of_pull_hom
-- name    : GlobalTheory.HeckeAmple.relAmple_of_pull_hom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:41:20.3715+00:00
-- url     : https://prove2.me/theorems/54069898-70ed-5bd7-a1e3-be247439a90a
-- title:
--   Hecke Ample: rel Ample of pull hom
-- statement:
--   The Hecke Ample construction uses the rel Ample of pull hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelAmpleDiagonalDescendedBundleGaloisCover.lean#L152-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelAmpleDiagonalDescendedBundleGaloisCover.lean#L152-L168

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_1f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleDiagonalDescendedBundleGaloisCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeAmple
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory

theorem GlobalTheory.HeckeAmple.relAmple_of_pull_hom {S : Scheme.{0}} {A B : Over S} [GrpObj B] (hB : IsAbelianScheme B) (ψ : A ⟶ B)
    [IsFinite ψ.left] [Flat ψ.left] [Surjective ψ.left] [LocallyOfFinitePresentation ψ.left]
    {M : LB B.left} (hM : M.IsLB) (hA : Out.RelAmple A (M.pull ψ.left)) : Out.RelAmple B M := by sorry
