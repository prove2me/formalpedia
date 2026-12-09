-- Prove2me | Theorems.hex_6e.hex_6d.Thm_GlobalTheory_FixLev_exists_section
-- name    : GlobalTheory.FixLev.exists_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T04:04:55.164306+00:00
-- url     : https://prove2.me/theorems/6e6d445b-1b06-53da-adc9-5f7ab053f5cf
-- title:
--   Fix Lev: exists section
-- statement:
--   The Fix Lev construction uses the exists section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FixLevCompactOpen.lean#L99-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FixLevCompactOpen.lean#L99-L124

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_98.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EntriesWellDefined
import Definitions.hex_97.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdempotentMulEntryEqZeroOfCutInverse
import Definitions.hex_f3.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsContinuousLocalGLEmbeddingSplitPlaceStatement
import Definitions.hex_27.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSupportedSubgroupOfSuppAtSplitPlaceMemStatement
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixProjEqOneOfSuppAtDistinctFinitePlaceStatement
import Definitions.hex_1a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitarySupportedSplitPlacesEqProdLocalPartsStatement
import Definitions.hex_73.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FixLevCompactOpen
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_fe.hex_f1.Thm_Formalism_DivisionValues_OperatorNormFrames_exists_section
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FixLev
variable {D : D7}

theorem GlobalTheory.FixLev.exists_section (V : HSp D) {n : ℕ} (k : Fin n → Type) [∀ i, Field (k i)] [∀ i, ValuativeRel (k i)]
    [∀ i, TopologicalSpace (k i)] [∀ i, IsNonarchimedeanLocalField (k i)] (q : ∀ i, SplitPt D (k i))
    (hq : Function.Injective fun i => (q i).v) (Y : Fin n → Type) [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (F : ∀ i, GlobalTheory.LocMod.Frame (k i) V.rank (Y i)) :
    ∃ Ψ : (∀ i, GL (Y i) (k i)) → GA D V, Continuous Ψ ∧ (∀ x, Ψ x ∈ grpAt V (fun p => ∃ i, p = (q i).v)) ∧
      (∀ x i, (mt V (Ψ x)).map (q i).pr = (F i).β * (x i).val * (F i).γ) ∧
      ∀ g ∈ grpAt V (fun p => ∃ i, p = (q i).v), ∀ x,
        (∀ i, (mt V g).map (q i).pr = (F i).β * (x i).val * (F i).γ) → Ψ x = g := by sorry
