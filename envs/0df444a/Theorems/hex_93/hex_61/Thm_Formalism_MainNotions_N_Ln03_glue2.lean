-- Prove2me | Theorems.hex_93.hex_61.Thm_Formalism_MainNotions_N_Ln03_glue2
-- name    : Formalism.MainNotions.N.Ln03.glue2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:06:25.840116+00:00
-- url     : https://prove2.me/theorems/93610027-c8f3-56ea-bedb-ee65c604e1e1
-- title:
--   Ln03: glue2
-- statement:
--   The Ln03 construction uses the glue2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicFrobeniusPowerSeriesX.lean#L41-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicFrobeniusPowerSeriesX.lean#L41-L67

import Definitions.hex_f8.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingStepsOf
import Definitions.hex_18.hex_f7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ExpRescaleCoeff
import Definitions.hex_49.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicFrobeniusPowerSeriesX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}

theorem Formalism.MainNotions.N.Ln03.glue2 [IsDomain O] (hR : Ring9 W) :
    ∃ w : (PowerSeries O)ˣ, (baseIdOf hR).ι (baseIdOf hR).Bs.q = (w : PowerSeries O) *
      (((Polynomial.cyclotomic PD.p O).comp (Polynomial.X + 1) : Polynomial O) : PowerSeries O) := by sorry
