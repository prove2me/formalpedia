-- Prove2me | Theorems.hex_af.hex_15.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_LevW_residue_q__0594b11dd0b4
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_LevW_residue_q__0594b11dd0b4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:04:41.417059+00:00
-- url     : https://prove2.me/theorems/af15d59b-f493-5824-bdb4-982ee9a81fa4
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 Lev W residue q  0594b11dd0b4: P2 M Formalism Main Notions Ramified Coefficient Chains S9 Lev W residue q  0594b11dd0b4
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 Lev W residue q  0594b11dd0b4 construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 Lev W residue q  0594b11dd0b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/XDvdLevCQ.lean#L75-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/XDvdLevCQ.lean#L75-L93

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_ee.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_XDvdLevCQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LevW
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_LevW_residue_q__0594b11dd0b4 [IsLocalRing O] (hp : PD.p.Prime) (hpm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O) :
    PowerSeries.map (IsLocalRing.residue O) W.q₀ = PowerSeries.X ^ (PD.p - 1) := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«LevW».«residue_q₀» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_LevW_residue_q__0594b11dd0b4
