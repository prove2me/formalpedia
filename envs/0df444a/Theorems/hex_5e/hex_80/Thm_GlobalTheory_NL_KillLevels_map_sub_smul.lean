-- Prove2me | Theorems.hex_5e.hex_80.Thm_GlobalTheory_NL_KillLevels_map_sub_smul
-- name    : GlobalTheory.NL.KillLevels.map_sub_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:24:06.289083+00:00
-- url     : https://prove2.me/theorems/5e8070fa-c851-5989-87b8-debb9dc9883e
-- title:
--   Kill Levels: map sub smul
-- statement:
--   The Kill Levels construction uses the map sub smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdGammaSubJumpUnitsAnnihilatesQuotient.lean#L117-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdGammaSubJumpUnitsAnnihilatesQuotient.lean#L117-L134

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqStdPowerSeriesAtZero
import Definitions.hex_d1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNIffExpansionStatement
import Definitions.hex_7f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNInvQPowGammaStableStatement
import Definitions.hex_60.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesTwistedScalingTriangularLaurentStatement
import Definitions.hex_92.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdGammaSubJumpUnitsAnnihilatesQuotient
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.KillLevels
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem GlobalTheory.NL.KillLevels.map_sub_smul {M : Type} [AddCommGroup M] [Module LL M] (W : LocWach PD LL O v n)
    (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL) (e : ↥(W.N T) →+ (ℤ → M))
    (he : ∀ (a : LetA O n) (x : ↥(W.N T)), e (a • x) = conv (W.lev i ζ a) (e x))
    (y : ℕ) (z : W.DD T) (d : O) (hz : W.Q ^ y • z ∈ W.N T) (hγz : W.Q ^ y • W.γ T z ∈ W.N T) :
    ∃ hz' : W.Q ^ y • (W.γ T z - d • z) ∈ W.N T, ∀ j : ℤ,
      e ⟨_, hz'⟩ j = e ⟨_, hγz⟩ j - algebraMap O LL d • e ⟨_, hz⟩ j := by sorry
