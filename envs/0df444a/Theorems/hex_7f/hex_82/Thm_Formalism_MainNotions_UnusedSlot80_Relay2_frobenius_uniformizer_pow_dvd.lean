-- Prove2me | Theorems.hex_7f.hex_82.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_frobenius_uniformizer_pow_dvd
-- name    : Formalism.MainNotions.UnusedSlot80.Relay2.frobenius_uniformizer_pow_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:19:12.352258+00:00
-- url     : https://prove2.me/theorems/7f82787a-e95f-56bc-a6d9-91b3cc6d6bfa
-- title:
--   Relay2: frobenius uniformizer pow dvd
-- statement:
--   The Relay2 construction uses the frobenius uniformizer pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L800-L827
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RelayGeneralCaseOfAdmissible.lean#L800-L827

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.UnusedSlot80.Relay2.frobenius_uniformizer_pow_dvd [IsDomain O] (h9 : Formalism.MainNotions.LiftingTheory.UniformizerRingClause W) (hO : ∀ c : O, ((PD.p : ℕ) : O) * c = 0 → c = 0)
    (Tr2 : ∀ j r : ℕ, ∃ u ∈ W.AΔ, ∃ u' ∈ W.AΔ, u * u' = 1 ∧
      ((W.φA ^ j) W.π₀) ^ r = u * W.π₀ ^ r * ∏ k ∈ Finset.range j, Formalism.MainNotions.LiftingTheory.pk W k ^ ((PD.p - 1) * r))
    (j y M r s E : ℕ) (hr : 1 ≤ r) (hM : 1 ≤ M) {a B : LetA O n} (ha : a ∈ W.AΔ)
    (h : ((PD.p : ℕ) : LetA O n) ^ s * ((W.φA ^ j) W.π₀) ^ r =
      a * ((PD.p : ℕ) : LetA O n) ^ E + B * Formalism.MainNotions.LiftingTheory.JJ W j y M) :
    ∃ a'' ∈ W.AΔ, a = W.π₀ * a'' := by sorry
