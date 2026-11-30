-- Prove2me | Theorems.hex_70.hex_1b.Thm_GlobalTheory_CompanionTheory_Hodge_Prism_homotopy
-- name    : GlobalTheory.CompanionTheory.Hodge.Prism.homotopy
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:09:20.289235+00:00
-- url     : https://prove2.me/theorems/701b0caa-ddb8-406b-928d-db056da30dcf
-- title:
--   Prism: homotopy
-- statement:
--   The Prism construction uses the homotopy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HtpyStOfCxSt.lean#L123-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HtpyStOfCxSt.lean#L123-L189

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_01.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HtpyStOfCxSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Prism
variable {R : Type} [CommRing R] {D : Type} [Category.{0} D] (G : D ⥤ CommAlgCat.{0} R)

theorem GlobalTheory.CompanionTheory.Hodge.Prism.homotopy (n : ℕ) (f : Cn (Cyl G) (n + 1)) :
    dn G n (hop G n f) + hop G (n + 1) (dn (Cyl G) (n + 1) f) =
      P G (𝟙 _) (lab (n + 2) 0) f - P G (𝟙 _) (lab (n + 2) (n + 2)) f := by sorry
