-- Prove2me | Theorems.hex_96.hex_44.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_smul_mem_N__7abbbfbe613b
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_smul_mem_N__7abbbfbe613b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:54:31.73045+00:00
-- url     : https://prove2.me/theorems/96448655-c70a-4d79-9d06-982b31a5b9fd
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series GS smul mem N  7abbbfbe613b: P2 M Formalism Main Notions N Frobenius Power Series GS smul mem N  7abbbfbe613b
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series GS smul mem N  7abbbfbe613b construction uses the P2 M Formalism Main Notions N Frobenius Power Series GS smul mem N  7abbbfbe613b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/GammaPi0EqPi0MulUnit.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/GammaPi0EqPi0MulUnit.lean#L84-L87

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

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_smul_mem_N__7abbbfbe613b (T : LocLat G Qp LL O) {a : LetA O n} (ha : a ∈ W.AΔ) {y : W.DD T}
    (hy : y ∈ W.NΔ T) : a • y ∈ W.NΔ T := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«GS».«smul_mem_NΔ» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_smul_mem_N__7abbbfbe613b
