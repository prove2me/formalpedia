-- Prove2me | Theorems.hex_d8.hex_d2.Thm_UpperTheory_norm_le_one_of_frobenius_eigenvector_mem_fil_zero
-- name    : UpperTheory.norm_le_one_of_frobenius_eigenvector_mem_fil_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:40:16.083693+00:00
-- url     : https://prove2.me/theorems/d8d2e501-7d89-54a9-84ee-db5c93c6461b
-- title:
--   Upper Theory: norm le one of frobenius eigenvector mem fil zero
-- statement:
--   The Upper Theory construction uses the norm le one of frobenius eigenvector mem fil zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/NormLeOneOfFrobeniusEigenvectorMemFilZero.lean#L5-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/NormLeOneOfFrobeniusEigenvectorMemFilZero.lean#L5-L71

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_45.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsAlgebraicElementOfAlgebraicVectorSubspace
import Definitions.hex_5d.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_NormLeOneOfFrobeniusEigenvectorMemFilZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology Polynomial

theorem UpperTheory.norm_le_one_of_frobenius_eigenvector_mem_fil_zero :
    ∀ {l : ℕ} [Fact l.Prime] (c : Bcr l) (δ : ℚ_[l]), c ≠ 0 → (PP l).φB c = algebraMap ℚ_[l] (Bcr l) δ * c → (PP l).ιB c ∈ ((PP l).PD (botExt l)).Fil 0 → ‖δ‖ ≤ 1 := by sorry
