-- Prove2me | Theorems.hex_c9.hex_80.Thm_GlobalTheory_Relabel_fibre_ext_of_torsion
-- name    : GlobalTheory.Relabel.fibre_ext_of_torsion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:35:33.129848+00:00
-- url     : https://prove2.me/theorems/c980ddd5-ca90-5109-b500-5dac72c135e1
-- title:
--   Relabel: fibre ext of torsion
-- statement:
--   The Relabel construction uses the fibre ext of torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ValuesIsoRespectsEndomorphismOfTorsionCompat.lean#L13-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ValuesIsoRespectsEndomorphismOfTorsionCompat.lean#L13-L56

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseTorsionAndEqOne
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuesIsoRespectsEndomorphismOfTorsionCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
open GlobalTheory GlobalTheory.Relabel

theorem GlobalTheory.Relabel.fibre_ext_of_torsion (hL : Laws) {S : Scheme.{0}} (P : PolAV S) {F : Type} [Field F] [IsAlgClosed F]
    (t : Sp F ⟶ S) {n : ℕ} (hn : 2 ≤ n) (hF : (n : F) ≠ 0) {Y : Over S} [IsSeparated Y.hom]
    (f g : Over.mk t ⊗ P.A ⟶ Y)
    (h : ∀ (j : ℕ) (b : Over.mk t ⟶ P.A), b ^ n ^ j = 1 → lift (𝟙 _) b ≫ f = lift (𝟙 _) b ≫ g)
    (b : Over.mk t ⟶ P.A) : lift (𝟙 _) b ≫ f = lift (𝟙 _) b ≫ g := by sorry
