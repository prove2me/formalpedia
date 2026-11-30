-- Prove2me | Theorems.hex_9b.hex_80.Thm_Formalism_MainNotions_WachCoordinates_Br_pull_mutual
-- name    : Formalism.MainNotions.WachCoordinates.Br.pull_mutual
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:53:40.652282+00:00
-- url     : https://prove2.me/theorems/9b807d71-3c0b-5b95-b579-3e0fd4c99ee0
-- title:
--   Br: pull mutual
-- statement:
--   The Br construction uses the pull mutual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondComparisonInCoordinates.lean#L399-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondComparisonInCoordinates.lean#L399-L439

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e0.hex_8d.Def_Lemmata_FirstBlockLemmaI_Imports
import Definitions.hex_0b.hex_aa.Def_Lemmata_GeneralBFactRightForm_Imports
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T : LocLat G Qp LL O}
variable {O' : Type} [CommRing O'] {B' : Formalism.ExponentWindows.E.Base O'} {n' : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O') V]

theorem Formalism.MainNotions.WachCoordinates.Br.pull_mutual (L : Formalism.ExponentWindows.E.Lat B' n' V) (m h : ZMod n' → ℕ) (hM : ∀ i, L.P5M i (m i))
    (hh : ∀ i, L.FrobeniusCobounded i (h i)) (c : ZMod n') {r : ℕ} (e : Fin r → V)
    (he : Submodule.span (PowerSeries O') (Set.range e) = L.N c) (k : ℕ) :
    ∃ α ∈ Pp B', ∃ β ∈ Pp B', (∀ a, β • L.phiIt c k (e a) ∈ L.N (c + ((k : ℕ) : ZMod n'))) ∧
      ∀ x ∈ L.N (c + ((k : ℕ) : ZMod n')),
        α • x ∈ Submodule.span (PowerSeries O') (Set.range fun a => L.phiIt c k (e a)) := by sorry
