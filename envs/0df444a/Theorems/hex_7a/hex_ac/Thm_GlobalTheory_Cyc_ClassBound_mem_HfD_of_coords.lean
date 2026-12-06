-- Prove2me | Theorems.hex_7a.hex_ac.Thm_GlobalTheory_Cyc_ClassBound_mem_HfD_of_coords
-- name    : GlobalTheory.Cyc.ClassBound.mem_HfD_of_coords
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:07:14.571946+00:00
-- url     : https://prove2.me/theorems/7aacd94b-bdef-5efc-b56b-e6a6cd4730b4
-- title:
--   Class Bound: mem Hf D of coords
-- statement:
--   The Class Bound construction uses the mem Hf D of coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineExtensionClassBound.lean#L108-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineExtensionClassBound.lean#L108-L138

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionBoundOfWeightHypStatement
import Definitions.hex_a9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesLatticeTrivialQuotientStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_b7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisOfSubmodule
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Cocycle
import Definitions.hex_c5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCocTmulOne
import Definitions.hex_92.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContractEquivariant
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExpStarZeroNear
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryBcrisOfDualExponentialZeroStatement
import Definitions.hex_3b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulMemHfDOfRestriction
import Definitions.hex_9a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLayerIff
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_63.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineExtensionClassBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.ClassBound
open TensorProduct
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1600000

theorem GlobalTheory.Cyc.ClassBound.mem_HfD_of_coords (P : LocPrime l) (K LL : FinExt l) (s : ℕ) (hK : K.1 ≤ Ks K s)
    (V : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (c : GQ l → ℚ_[l])
    (hV : ∀ (g : ↥(GK K)) (x : V.V), V.ρ g x = c g • x) {n : ℕ}
    (w : Module.Basis (Fin n) ℚ_[l] V.V) (hw : ∀ x : V.V, x ∈ V.L.T ↔ ∀ i, ‖w.repr x i‖ ≤ 1)
    (hwc : Continuous w.equivFun.symm) (f₀ : ↥(GK K) → V.V)
    (hf₀ : ∀ g h, f₀ (g * h) - (f₀ g + V.ρ g (f₀ h)) ∈ V.L.T) (z : Fin n → GQ l → ℚ_[l])
    (hz : ∀ i, CocOn (Gj K s) (fun σ y => c σ * y) Set.univ (z i)) (x : Fin n → P.R.B)
    (hx : ∀ i, ∀ σ ∈ Gj K s, algebraMap ℚ_[l] P.R.B (z i σ) = c σ • P.actQ σ (x i) - x i)
    (hzf : ∀ i (g : ↥(GK K)), (g : GQ l) ∈ Gj K s → ‖z i g - w.repr (f₀ g) i‖ ≤ 1) :
    (fun g => (l ^ (padicValNat l (Module.finrank ℚ_[l] ↥(Ks K s)) -
      padicValNat l (Module.finrank ℚ_[l] ↥K.1)) : ℕ) •
        (Submodule.Quotient.mk (f₀ g) : V.V ⧸ V.L.T)) ∈ HfD (P.PD K) V.L := by sorry
