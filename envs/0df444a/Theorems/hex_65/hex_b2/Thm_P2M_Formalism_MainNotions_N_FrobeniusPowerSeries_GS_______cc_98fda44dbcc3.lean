-- Prove2me | Theorems.hex_65.hex_b2.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_______cc_98fda44dbcc3
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_______cc_98fda44dbcc3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:51:20.923152+00:00
-- url     : https://prove2.me/theorems/65b2a233-f1b6-4808-8e38-099ee05e2770
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series GS       cc 98fda44dbcc3: P2 M Formalism Main Notions N Frobenius Power Series GS       cc 98fda44dbcc3
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series GS       cc 98fda44dbcc3 construction uses the P2 M Formalism Main Notions N Frobenius Power Series GS       cc 98fda44dbcc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/GammaPi0EqPi0MulUnit.lean#L192-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/GammaPi0EqPi0MulUnit.lean#L192-L195

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.GS
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
variable {W}

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_______cc_98fda44dbcc3 (hR : RD W) : constantCoeff (W.γ₀ W.gam W.π₀₁) = 0 := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«GS».«γ₀π₀₁_cc» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_______cc_98fda44dbcc3
