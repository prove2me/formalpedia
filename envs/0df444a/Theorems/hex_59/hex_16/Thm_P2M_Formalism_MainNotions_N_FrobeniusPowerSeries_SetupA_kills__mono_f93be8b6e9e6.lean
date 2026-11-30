-- Prove2me | Theorems.hex_59.hex_16.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_kills__mono_f93be8b6e9e6
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_kills__mono_f93be8b6e9e6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:28:28.884701+00:00
-- url     : https://prove2.me/theorems/5916f533-a8d9-52cf-9b35-ebd782986491
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series Setup A kills  mono f93be8b6e9e6: P2 M Formalism Main Notions N Frobenius Power Series Setup A kills  mono f93be8b6e9e6
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series Setup A kills  mono f93be8b6e9e6 construction uses the P2 M Formalism Main Notions N Frobenius Power Series Setup A kills  mono f93be8b6e9e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LenTLeThree.lean#L378-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LenTLeThree.lean#L378-L387

import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_e3.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LenTLeThree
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_kills__mono_f93be8b6e9e6 (W : LocWach PD LL O v n) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (c : ZMod n) {r r' : ℕ} (hr : r ≤ r') (h : Formalism.MainNotions.LiftingTheory.KillsΔ W F c (Formalism.MainNotions.LiftingTheory.lp W r)) :
    Formalism.MainNotions.LiftingTheory.KillsΔ W F c (Formalism.MainNotions.LiftingTheory.lp W r') := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«SetupA».«killsΔ_mono» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_kills__mono_f93be8b6e9e6
