-- Prove2me | Theorems.hex_a0.hex_50.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_map_N__cb6fad406368
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_map_N__cb6fad406368
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:50:12.004779+00:00
-- url     : https://prove2.me/theorems/a0505b0e-5cc2-458c-928f-2ce6b0ef931a
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series Types A map N  cb6fad406368: P2 M Formalism Main Notions N Frobenius Power Series Types A map N  cb6fad406368
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series Types A map N  cb6fad406368 construction uses the P2 M Formalism Main Notions N Frobenius Power Series Types A map N  cb6fad406368 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/Pi0MemADelta.lean#L100-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/Pi0MemADelta.lean#L100-L105

import Definitions.hex_bf.hex_0f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCoreT
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
open Formalism.MainNotions.N.FrobeniusPowerSeries.TypesA
variable (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_map_N__cb6fad406368 {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L) (hT₁ : IsCrys PD T₁.ρ) (hT₂ : IsCrys PD T₂.ρ)
    {y : W.DD T₁} (hy : y ∈ W.NΔ T₁) :
    W.map F y ∈ W.NΔ T₂ := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«TypesA».«map_NΔ» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_map_N__cb6fad406368
