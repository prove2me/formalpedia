-- Prove2me | Theorems.hex_cd.hex_c2.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesD__Dpow_letter_2d036c224ee2
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesD__Dpow_letter_2d036c224ee2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:32:08.042068+00:00
-- url     : https://prove2.me/theorems/cdc251a2-5491-5308-a0b2-902832f96b91
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series Types D  Dpow letter 2d036c224ee2: P2 M Formalism Main Notions N Frobenius Power Series Types D  Dpow letter 2d036c224ee2
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series Types D  Dpow letter 2d036c224ee2 construction uses the P2 M Formalism Main Notions N Frobenius Power Series Types D  Dpow letter 2d036c224ee2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/CmpDSmulLetter.lean#L69-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/CmpDSmulLetter.lean#L69-L79

import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CmpDSmulLetter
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
variable [FiniteDimensional Qp LL]
variable (W : LocWach PD LL O v n) (A : ArcP n) {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (c : ZMod n) {d : ℕ} (b : Fin d → W.DD T₂) (sol : Fin d → ℕ → Fin d → LL) (k₀ : Fin d)
open Formalism.MainNotions.N.FrobeniusPowerSeries.TypesD
variable (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesD__Dpow_letter_2d036c224ee2 {T : LocLat G Qp LL O} {i : ZMod n} {x : W.DD T}
    (hx : (letE (O := O) i : LetA O n) • x = x) (e : ℕ) :
    (letE (O := O) (i + (e : ZMod n)) : LetA O n) • ((W.φD T) ^ e) x = ((W.φD T) ^ e) x := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«TypesD».«φDpow_letter» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesD__Dpow_letter_2d036c224ee2
