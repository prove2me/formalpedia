-- Prove2me | Theorems.hex_c0.hex_ca.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_MC_rank_le
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.MC.rank_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:58:55.944916+00:00
-- url     : https://prove2.me/theorems/c0ca9a0a-cfa9-592c-86c7-3d966f2b4300
-- title:
--   MC: rank le
-- statement:
--   The MC construction uses the rank le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ConstantCoeffQZeroEqP.lean#L169-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ConstantCoeffQZeroEqP.lean#L169-L228

import Mathlib
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_81.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSAddLeft
import Definitions.hex_c3.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsInfFilVEqBot
import Definitions.hex_51.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IndepOfSpan
import Definitions.hex_59.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ConstantCoeffQZeroEqP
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.MC
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.MC.rank_le (hFr : IsFractionRing O LL) (T : LocLat G Qp LL O) (c : ZMod n) {r : ℕ}
    {b : Fin r → W.DD T} (hbS : ∀ j, b j ∈ W.Nl T c)
    (hu : ∀ x ∈ W.Nl T c, ∃! a : Fin r → PowerSeries O,
      x = ∑ j, (Pi.single c (a j) : LetA O n) • b j)
    (h3 : Formalism.MainNotions.DeltaInvariantLattices.p3 W T) [FiniteDimensional LL ↥(Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c)] :
    r ≤ finrank LL ↥(Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c) := by sorry
