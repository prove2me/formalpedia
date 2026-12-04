-- Prove2me | Theorems.hex_68.hex_ba.Thm_UpperTheory_V_Loc_drWt0
-- name    : UpperTheory.V.Loc.drWt0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:04:16.994829+00:00
-- url     : https://prove2.me/theorems/68ba42c0-3cec-544c-8118-cbe6532e4670
-- title:
--   Loc: dr Wt0
-- statement:
--   The Loc construction uses the dr Wt0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/MulMemDeRhamPeriodFiltrationOfMemZero.lean#L845-L914
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/MulMemDeRhamPeriodFiltrationOfMemZero.lean#L845-L914

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_b1.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OpenField
import Definitions.hex_44.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsMonicUnitCoeffZeroAnnihilatingOfSpectrumNo
import Definitions.hex_a8.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_InertiaFixesOfFrobeniusAnnihilatedMemFilZero
import Definitions.hex_28.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_NormLeOneOfMemSpectrumFrobeniusMatrixFilZero
import Definitions.hex_76.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriods
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComparisonIsFiltered
import Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KummerNotFrac
import Definitions.hex_76.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankDpstUnramifiedLeDimRepresentation
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_e6.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MulMemDeRhamPeriodFiltrationOfMemZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
noncomputable section

theorem UpperTheory.V.Loc.drWt0 :
    GlobalTheory.Published.DeRhamPotSemistable → ∀ {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* GQ l) (hφ : IsOpenEmbedding φ) {A : Type} [CommRing A] [Algebra ℚ_[l] A] {V : Type} [AddCommGroup V] [Module A V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] A V] [FiniteDimensional ℚ_[l] V] [TopologicalSpace V] [IsModuleTopology ℚ_[l] V] [IsTopologicalAddGroup V] [ContinuousConstSMul A V] (ρ : Representation A G V), ContAction ρ → IsDr φ ρ → FilD φ ρ 0 = Ddr φ ρ → FilD φ ρ 1 = ⊥ → ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ g ∈ U, φ g ∈ Iq l → ρ g = 1 := by sorry
