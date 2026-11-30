-- Prove2me | Theorems.hex_d3.hex_bd.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_keyF__c7ceaf5d8383
-- name    : P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_keyF__c7ceaf5d8383
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:38:22.262531+00:00
-- url     : https://prove2.me/theorems/d3bd1435-6cf6-5c81-9aa9-5f531911d385
-- title:
--   P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data key F  c7ceaf5d8383: P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data key F  c7ceaf5d8383
-- statement:
--   The P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data key F  c7ceaf5d8383 construction uses the P2 M Formalism Main Notions Crystalline Lifting Inputs truncated Series Data key F  c7ceaf5d8383 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EqUniformizerSmulOfLevelOne.lean#L390-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EqUniformizerSmulOfLevelOne.lean#L390-L409

import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Definitions.hex_7e.hex_40.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsTruncIff
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqUniformizerSmulOfLevelOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_keyF__c7ceaf5d8383 (hπ : W.π₀ ∈ W.AΔ)
    (h2 : ∀ j r : ℕ, ∃ u ∈ W.AΔ, ∃ u' ∈ W.AΔ, u * u' = 1 ∧
      ((W.φA ^ j) W.π₀) ^ r = u * W.π₀ ^ r * ∏ k ∈ Finset.range j, Formalism.MainNotions.LiftingTheory.pk W k ^ ((PD.p - 1) * r))
    (T : LocLat G Qp LL O) (i : ZMod n) {j : ℕ} (hj : 1 ≤ j) {M X K : ℕ} (hMK : M ≤ K)
    (hXK : X ≤ (PD.p - 1) * K) {x : W.DD T} (hx : Formalism.MainNotions.LiftingTheory.InNΔi W T i x) :
    Formalism.MainNotions.ArcLiftingSetup.InFP W T i j (Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X) (((W.φD T) ^ j) (W.π₀ ^ K • x)) := by sorry

alias «Formalism».«MainNotions».«CrystallineLiftingInputs».«truncatedSeriesData».«keyF'» := P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_keyF__c7ceaf5d8383
