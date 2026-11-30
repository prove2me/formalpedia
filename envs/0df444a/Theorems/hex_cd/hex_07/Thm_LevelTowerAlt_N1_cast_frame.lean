-- Prove2me | Theorems.hex_cd.hex_07.Thm_LevelTowerAlt_N1_cast_frame
-- name    : LevelTowerAlt.N1.cast_frame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:14:44.00586+00:00
-- url     : https://prove2.me/theorems/cd07a627-f8bb-44dc-b7e1-f3e663afeb0f
-- title:
--   N1: cast frame
-- statement:
--   The N1 construction uses the cast frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsUnitOfSum.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsUnitOfSum.lean#L58-L61

import Mathlib
import Definitions.hex_99.hex_61.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_DeterminantLatticeGradedTensor
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_59.hex_ae.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsUnitOfSum
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Matrix MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.TiePrimes
open LevelTowerAlt LevelTowerAlt.N1
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {V : Type} [AddCommGroup V] [Module Ω V] {r : ℕ}

theorem LevelTowerAlt.N1.cast_frame {r' : ℕ} (e : r' = r) {L : Lat ξ V} {b : Fin r → V} {p : Cpt ξ} (h : L.IsFrameAt b p) :
    L.IsFrameAt (b ∘ Fin.cast e) p := by sorry
