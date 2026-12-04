-- Prove2me | Theorems.hex_55.hex_75.Thm_GlobalTheory_PairScheme_exists_pairRep
-- name    : GlobalTheory.PairScheme.exists_pairRep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:43:30.967485+00:00
-- url     : https://prove2.me/theorems/5575ad58-f363-5cfd-a174-d37a6d08bfc8
-- title:
--   Pair Scheme: exists pair Rep
-- statement:
--   The Pair Scheme construction uses the exists pair Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsTorsionPairRepresentative.lean#L94-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsTorsionPairRepresentative.lean#L94-L142

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ed.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPullbackPow
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueIota
import Definitions.hex_11.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FormallyUnramifiedMulInvertibleInteger
import Definitions.hex_b8.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionPairRepresentative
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory GlobalTheory.PairScheme
open GlobalTheory.TorusModel GlobalTheory.TorsionFormCompare
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {Gt : Over (Sp R)} [GrpObj Gt]
  {Φ : ∀ T, (T ⟶ Gt) ≃ GtPt D T}

theorem GlobalTheory.PairScheme.exists_pairRep [CharZero R] [IsCommMonObj Gt] (hΦ : Represents Φ) {W : (Sp R).Opens} (ψW : PsiOn D W) {k : ℕ}
    (hk : 1 ≤ k) [IsFinite ((𝟙 Gt) ^ k : Gt ⟶ Gt).left] [Flat ((𝟙 Gt) ^ k : Gt ⟶ Gt).left]
    [Surjective ((𝟙 Gt) ^ k : Gt ⟶ Gt).left] (y : D.X)
    (hι : ∀ T : Over W.toScheme, ∃! g : GtPt D (overW W T), GtPt.IsIotaW ψW y g) :
    ∃ (N : Over W.toScheme) (p₀ : QkPtW D W ψW k N), PairRep ψW k y N p₀ := by sorry
