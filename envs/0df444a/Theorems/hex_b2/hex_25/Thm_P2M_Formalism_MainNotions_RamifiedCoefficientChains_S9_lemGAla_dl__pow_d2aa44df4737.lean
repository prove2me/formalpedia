-- Prove2me | Theorems.hex_b2.hex_25.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGAla_dl__pow_d2aa44df4737
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGAla_dl__pow_d2aa44df4737
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:22:20.694561+00:00
-- url     : https://prove2.me/theorems/b225ed81-53c5-5de3-8dea-51588c943e74
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 lem GAla dl  pow d2aa44df4737: P2 M Formalism Main Notions Ramified Coefficient Chains S9 lem GAla dl  pow d2aa44df4737
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 lem GAla dl  pow d2aa44df4737 construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 lem GAla dl  pow d2aa44df4737 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PullbackLevelTwoToOne.lean#L31-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PullbackLevelTwoToOne.lean#L31-L46

import Definitions.hex_83.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaGsOfLemGAB
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_50.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_PullbackLevelTwoToOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGAla_dl__pow_d2aa44df4737 (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) {i : ZMod n} {x : W.DD T}
    (hx : Formalism.MainNotions.CrystallineLiftingInputs.DL W T i x) (k : ℕ) :
    Formalism.MainNotions.CrystallineLiftingInputs.DL W T (i + (k : ZMod n)) (((W.φD T) ^ k) x) := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«lemGAla_dl_φpow» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGAla_dl__pow_d2aa44df4737
