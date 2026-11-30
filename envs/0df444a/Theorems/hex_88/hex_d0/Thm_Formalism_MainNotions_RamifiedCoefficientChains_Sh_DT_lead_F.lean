-- Prove2me | Theorems.hex_88.hex_d0.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_lead_F
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT.lead_F
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:32:32.123414+00:00
-- url     : https://prove2.me/theorems/88d0e97a-0b85-5a15-9425-b38cee40319c
-- title:
--   DT: lead F
-- statement:
--   The DT construction uses the lead F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EvaluationAtUniformizerPower.lean#L1195-L1214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EvaluationAtUniformizerPower.lean#L1195-L1214

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.CrystallineLiftingInputs (DL pullJ)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT.lead_F (hR : BT.Ring9 W) (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL)
    (_hζ : IsPrimitiveRoot ζ PD.p)
    (hA1 : ∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T) (j : ℤ),
      W.levN T i ζ ⟨_, hk⟩ j ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i ∧ (j < k → W.levN T i ζ ⟨_, hk⟩ j = 0))
    {r : ℕ} (e' : Fin r → W.DD T) (he' : ∀ k, e' k ∈ W.N T) (M : ℕ)
    (hmem : ∀ k, Formalism.MainNotions.LiftingTheory.qp W ^ M • W.φD T (e' k) ∈ W.N T) (k : Fin r) (j : ℤ) :
    (j < M → W.levN T i ζ ⟨_, hmem k⟩ j = 0) ∧ W.levN T i ζ ⟨_, hmem k⟩ j ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T i := by sorry
