-- Prove2me | Theorems.hex_b3.hex_36.Thm_GlobalTheory_T_galois_inv_complexPadic_periodMatrix
-- name    : GlobalTheory.T.galois_inv_complexPadic_periodMatrix
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:41:09.111506+00:00
-- url     : https://prove2.me/theorems/b336934d-ea2d-5dc2-b761-adb3c69e1eb9
-- title:
--   T: galois inv complex Padic period Matrix
-- statement:
--   The T construction uses the galois inv complex Padic period Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisInvComplexPadicPeriodMatrixStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisInvComplexPadicPeriodMatrixStatement.lean#L7-L8

import Mathlib
import Definitions.hex_df.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisInvComplexPadicPeriodMatrix
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_73.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisInvComplexPadicPeriodMatrixStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.galois_inv_complexPadic_periodMatrix : ∀ (l : ℕ) [Fact l.Prime] (n : Type) [Fintype n] [DecidableEq n] (K : FinExt l) (ρ : ↥(GK K) →* GL n ℚ_[l]) (M : GL n ℂ_[l]), (∀ g : ↥(GK K), (ρ g : Matrix n n ℚ_[l]).map (algebraMap ℚ_[l] ℂ_[l]) * (M : Matrix n n ℂ_[l]).map (Formalism.Per.σC (g : GQ l)) = M) → ∀ g : ↥(GK K), ((M⁻¹ : GL n ℂ_[l]) : Matrix n n ℂ_[l]).map (Formalism.Per.σC (g : GQ l)) = ((M⁻¹ : GL n ℂ_[l]) : Matrix n n ℂ_[l]) * (ρ g : Matrix n n ℚ_[l]).map (algebraMap ℚ_[l] ℂ_[l]) := by sorry
