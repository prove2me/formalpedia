-- Prove2me | Theorems.hex_90.hex_b4.Thm_GlobalTheory_LeviDesc_OrbFin_exists_compact_krylov
-- name    : GlobalTheory.LeviDesc.OrbFin.exists_compact_krylov
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:47:35.616221+00:00
-- url     : https://prove2.me/theorems/90b4db1c-7f85-517e-8629-b951a6192587
-- title:
--   Orb Fin: exists compact krylov
-- statement:
--   The Orb Fin construction uses the exists compact krylov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteParabolicDoubleCosetsOrbitalIntegral.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteParabolicDoubleCosetsOrbitalIntegral.lean#L42-L45

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_0e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerBlockLeParabolic
import Definitions.hex_61.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrylovApply
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_a3.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitDetKrylovMatrixOfSeparableStatement
import Definitions.hex_35.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrylovMatrixConjEqOfCharpolyEqStatement
import Definitions.hex_83.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactInvertibleKrylovMatricesStatement
import Definitions.hex_70.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteParabolicDoubleCosetsOrbitalIntegral
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LeviDesc GlobalTheory.LeviDesc.OrbFin
open GlobalTheory.LeviDesc.Krylov

theorem GlobalTheory.LeviDesc.OrbFin.exists_compact_krylov (E : Type) [Field E] [NumberField E] (w : Pl E) (r : ℕ) (Ω : Set (GLw r w))
    (hΩ : IsCompact Ω) (h : ∀ y ∈ Ω, ∃ e, IsUnit (krylov y.val e).det) :
    ∃ C : Set (GLw r w), IsCompact C ∧ ∀ y ∈ Ω, ∃ e, ∃ c ∈ C, c.val = krylov y.val e := by sorry
