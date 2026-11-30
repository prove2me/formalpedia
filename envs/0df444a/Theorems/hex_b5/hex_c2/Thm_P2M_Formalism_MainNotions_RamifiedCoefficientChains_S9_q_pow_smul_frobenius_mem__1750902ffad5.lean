-- Prove2me | Theorems.hex_b5.hex_c2.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_q_pow_smul_frobenius_mem__1750902ffad5
-- name    : P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_q_pow_smul_frobenius_mem__1750902ffad5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:29:03.862838+00:00
-- url     : https://prove2.me/theorems/b5c2b4a5-5cd6-5331-914c-4e3467e45b6c
-- title:
--   P2 M Formalism Main Notions Ramified Coefficient Chains S9 q pow smul frobenius mem  1750902ffad5: P2 M Formalism Main Notions Ramified Coefficient Chains S9 q pow smul frobenius mem  1750902ffad5
-- statement:
--   The P2 M Formalism Main Notions Ramified Coefficient Chains S9 q pow smul frobenius mem  1750902ffad5 construction uses the P2 M Formalism Main Notions Ramified Coefficient Chains S9 q pow smul frobenius mem  1750902ffad5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PullbackLevelTwoToOne.lean#L117-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PullbackLevelTwoToOne.lean#L117-L126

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

theorem P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_q_pow_smul_frobenius_mem__1750902ffad5 (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (hR : Formalism.MainNotions.LiftingTheory.lifta_Ring W)
    (hs : W.s = 1) {M h : ZMod n → ℕ} (h5 : Formalism.MainNotions.DeltaInvariantLattices.p5 W T M h) (c : ZMod n) :
    ∀ x, x ∈ W.N T → Formalism.MainNotions.CrystallineLiftingInputs.DL W T c x →
      Formalism.MainNotions.LiftingTheory.qp W ^ M (c + 1) • W.φD T x ∈ W.N T := by sorry

alias «Formalism».«MainNotions».«RamifiedCoefficientChains».«S9».«q_pow_smul_frobenius_mem'» := P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_q_pow_smul_frobenius_mem__1750902ffad5
