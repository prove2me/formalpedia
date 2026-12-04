-- Prove2me | Theorems.hex_84.hex_3d.Thm_CompanionTheory_Rg_FlSep_finite_orbits
-- name    : CompanionTheory.Rg.FlSep.finite_orbits
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:14:52.078372+00:00
-- url     : https://prove2.me/theorems/843d206f-af34-577c-ab10-1d4bee4517ae
-- title:
--   Fl Sep: finite orbits
-- statement:
--   The Fl Sep construction uses the finite orbits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/UnitaryAdmissibility/ArchimedeanUnitaryDual/ArchimedeanDenseStabilizers/StabOfMemLevelOpen.lean#L312-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/UnitaryAdmissibility/ArchimedeanUnitaryDual/ArchimedeanDenseStabilizers/StabOfMemLevelOpen.lean#L312-L332

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_3e.hex_b2.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_ArchimedeanDenseStabilizers_DenseRangeOfNotIsReal
import Definitions.hex_03.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHeightBasePairEqModuleProduct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_7d.hex_a2.Def_Formalism_LocalToGlobal_IndefiniteReal_CoreTExist
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_a2.hex_50.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_ArchimedeanDenseStabilizers_StabOfMemLevelOpen
import Theorems.hex_ec.hex_11.Thm_Formalism_L2_Col_DecoSet_finite_orbits
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open scoped TensorProduct Matrix Pointwise
noncomputable section
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.FlSep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J}

theorem CompanionTheory.Rg.FlSep.finite_orbits {v : HeightOneSpectrum (𝓞 F)} {K : Subgroup (GLoc σ J v)} {W : Subgroup (GAd σ J)}
    (hW : W ≤ K.comap (proj σ J v)) {T : Finset (GAd σ J)}
    (hT : ∀ x, ∃ (γ : GRat σ J), ∃ a ∈ T, ∃ w ∈ W, x = ratEmb σ J γ * a * w) :
    Finite (MulAction.orbitRel.Quotient (ratGroup σ J v W) (GLoc σ J v ⧸ K)) := by sorry
