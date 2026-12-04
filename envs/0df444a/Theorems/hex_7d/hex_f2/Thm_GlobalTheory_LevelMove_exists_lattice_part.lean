-- Prove2me | Theorems.hex_7d.hex_f2.Thm_GlobalTheory_LevelMove_exists_lattice_part
-- name    : GlobalTheory.LevelMove.exists_lattice_part
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:37:59.737872+00:00
-- url     : https://prove2.me/theorems/7df27cef-0a4f-5acd-b235-6d83a0e0b64c
-- title:
--   Level Move: exists lattice part
-- statement:
--   The Level Move construction uses the exists lattice part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ExistsLatticePart.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/ExistsLatticePart.lean#L50-L52

import Mathlib
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_20.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RigidAndInjective
import Definitions.hex_70.hex_54.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsLatticePart
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.LevelMove
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {c : Coeff l} {k : Type} [Field k] {bF : c.F →+* k} (a : ArcIn D l (RingHom.id c.F) k bF)

theorem GlobalTheory.LevelMove.exists_lattice_part {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (hB : D.TauBimult) (F : Type) [Field F]
    [IsAlgClosed F] [Algebra (FractionRing R) F] (n : ℕ) (hn : 0 < n) (y : D.X) : ∃ p : QkPt D F n, p.y = y := by sorry
