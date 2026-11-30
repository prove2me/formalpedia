-- Prove2me | Theorems.hex_86.hex_5c.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_Step2L_invariantLetter_sub__a7752dd114e6
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_Step2L_invariantLetter_sub__a7752dd114e6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:23:38.167643+00:00
-- url     : https://prove2.me/theorems/865c2cab-afc5-51a6-b3c7-b00f74f7fcb5
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 Extension Lemma Alt Step2 L invariant Letter sub  a7752dd114e6: P2 M Formalism Main Notions Ramified Coefficient Chains S9 Extension Lemma Al
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 Extension Lemma Alt Step2 L invariant Letter sub  a7752dd114e6 construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 Extension Lemma Alt Step2 L invariant Letter sub  a7752dd114e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InvariantLetterIdempotentOfFixed.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InvariantLetterIdempotentOfFixed.lean#L68-L70

import Definitions.hex_7e.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsTruncIff
import Definitions.hex_3e.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_Pi0PowSmulInjective
import Definitions.hex_49.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsInIInPNPowSmulSubMap
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_42.hex_9a.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantLetterIdempotentOfFixed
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
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.Step2L
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX)
open Formalism.MainNotions.N.Pv.LocalLengthBound
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_Step2L_invariantLetter_sub__a7752dd114e6 {i : ZMod n} {x x' : W.DD T} (h : DL W T i x) (h' : DL W T i x') :
    DL W T i (x - x') := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«ExtensionLemmaAlt».«Step2L».«invariantLetter_sub'» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_Step2L_invariantLetter_sub__a7752dd114e6
