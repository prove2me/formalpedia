-- Prove2me | Theorems.hex_67.hex_46.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT__D_mem_pullJ_f097c5a9478b
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT__D_mem_pullJ_f097c5a9478b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:27:34.253208+00:00
-- url     : https://prove2.me/theorems/67460708-d79c-5550-93db-2ee8c3d773ff
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains Sh ZT  D mem pull J f097c5a9478b: P2 M Formalism Main Notions Ramified Coefficient Chains Sh ZT  D mem pull J f097c5a9478b
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains Sh ZT  D mem pull J f097c5a9478b construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains Sh ZT  D mem pull J f097c5a9478b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingHypothesesOfCrystalline.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingHypothesesOfCrystalline.lean#L90-L99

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
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX TCase IsTrunc InI IsSer IsRem eY PolesFin)
open Formalism.MainNotions.LiftingTheory (qp pk CaseA)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {T : LocLat G Qp LL O}

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT__D_mem_pullJ_f097c5a9478b {i : ZMod n} {j : ℕ} {δ : W.Gam} (hδ : δ ∈ W.DelF) {p : W.DD T}
    (hp : p ∈ pullJ W T i j) : W.γD T δ p ∈ pullJ W T i j := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«Sh».«ZT».«γD_mem_pullJ» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT__D_mem_pullJ_f097c5a9478b
