-- Prove2me | Theorems.hex_7b.hex_85.Thm_GlobalTheory_IoExtend_cf_comm
-- name    : GlobalTheory.IoExtend.cf_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:56:55.804617+00:00
-- url     : https://prove2.me/theorems/7b851e34-6cb6-501e-a9b5-ea52bf8dad28
-- title:
--   Io Extend: cf comm
-- statement:
--   The Io Extend construction uses the cf comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorValuedLiftFieldChange.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorValuedLiftFieldChange.lean#L44-L52

import Mathlib
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_46.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemOfForallLocP
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_73.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FFVMap
import Definitions.hex_54.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorValuedLiftFieldChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FieldBC
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IoExtend
variable {K K' : Type} [Field K] [Field K'] (j : K →+* K') {σ τ : Type}

theorem GlobalTheory.IoExtend.cf_comm {φ : K' →+ K} (hφ : ∀ a x, φ (j a * x) = a * φ x)
    (T : MvPolynomial σ K →ₗ[K] MvPolynomial τ K) (T' : MvPolynomial σ K' →ₗ[K'] MvPolynomial τ K')
    (h : ∀ Q, T' (map j Q) = map j (T Q)) (P : MvPolynomial σ K') : cf φ (T' P) = T (cf φ P) := by sorry
