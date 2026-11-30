-- Prove2me | Theorems.hex_d1.hex_4b.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_dl_of____ceb37404764a
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_dl_of____ceb37404764a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:25:09.685551+00:00
-- url     : https://prove2.me/theorems/d14b62a4-05ed-5038-9e3c-9febbb810e7d
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains Sh ZT dl of    ceb37404764a: P2 M Formalism Main Notions Ramified Coefficient Chains Sh ZT dl of    ceb37404764a
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains Sh ZT dl of    ceb37404764a construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains Sh ZT dl of    ceb37404764a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingHypothesesOfCrystalline.lean#L412-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingHypothesesOfCrystalline.lean#L412-L417

import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_79.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingHypothesesOfCrystalline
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX TCase IsTrunc InI IsSer IsRem eY PolesFin TTool2 THor)
open Formalism.MainNotions.LiftingTheory (qp pk CaseA)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W} {T : LocLat G Qp LL O} (hR9 : R9 W T)
include hR9

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_dl_of____ceb37404764a {i : ZMod n} {x' y : W.DD T} (hy : DL W T i y) (h : y = W.π₀ • x') : DL W T i x' := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«Sh».«ZT».«dl_of_π₀» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_dl_of____ceb37404764a
