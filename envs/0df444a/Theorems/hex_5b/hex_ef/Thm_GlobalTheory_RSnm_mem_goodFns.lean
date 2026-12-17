-- Prove2me | Theorems.hex_5b.hex_ef.Thm_GlobalTheory_RSnm_mem_goodFns
-- name    : GlobalTheory.RSnm.mem_goodFns
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:45:00.519906+00:00
-- url     : https://prove2.me/theorems/5bef9a79-f3d2-58e3-8270-95c6eeeec77e
-- title:
--   RSnm: mem good Fns
-- statement:
--   The RSnm construction uses the mem good Fns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RsIntegralEntireTheta.lean#L86-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RsIntegralEntireTheta.lean#L86-L98

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_f9.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemContraIff
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_19.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeAdelicMatrixIntegralTranslate
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_d2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegrableOnMinAbsDetInvFundamentalDomainStatement
import Definitions.hex_c2.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MellinTypeIntegralEntireOfRapidDecayStatement
import Definitions.hex_2d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchwartzBruhatIntegrableMomentsStatement
import Definitions.hex_6f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsIntegralEntireTheta
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.ShortVecDecay
open GlobalTheory GlobalTheory.RSnm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.RSnm.mem_goodFns (ha : 0 < a) {π : CuspSub E a} (hπ : π.IsUnitary) {F : GA E a → ℂ}
    (hF : F ∈ π.V.map (Sm E a).subtype ⊔ GlobalTheory.JSW.smoothSpan π) : F ∈ goodFns a := by sorry
