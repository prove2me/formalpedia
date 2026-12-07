-- Prove2me | Theorems.hex_ce.hex_f9.Thm_GlobalTheory_T_prism_comparisonMatrix_pow_smul_bounded_on_disc
-- name    : GlobalTheory.T.prism_comparisonMatrix_pow_smul_bounded_on_disc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:02:40.690234+00:00
-- url     : https://prove2.me/theorems/cef9a2e1-8b14-5069-b5b2-38eca0790988
-- title:
--   T: prism comparison Matrix pow smul bounded on disc
-- statement:
--   The T construction uses the prism comparison Matrix pow smul bounded on disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrismComparisonMatrixPowSmulBoundedOnDiscStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrismComparisonMatrixPowSmulBoundedOnDiscStatement.lean#L9-L10

import Mathlib
import Definitions.hex_5b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismComparisonMatrixPowSmulBoundedOnDisc
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_fc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Imports
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismComparisonMatrixPowSmulBoundedOnDiscStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prism_comparisonMatrix_pow_smul_bounded_on_disc : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (d : ℕ) (ρ : ↥(GK K) → Matrix (Fin d) (Fin d) ℤ_[l]) (τ : Ainf l) (s : Seed bk d ρ τ) (ht : Height s), bk.IsPer τ → ∀ (B : Obj l ↥(OL K)) (f g : Hom bk.prism B) (ι : Type), TopBasis (BK.hf f) bk.J ι → ∀ ε : Matrix (Fin d) (Fin d) (Disc l (BK.hf f X) bk.ρ₀), ht.Rel (BK.hf f X) f g ε → ∃ (k : ℕ) (x : Matrix (Fin d) (Fin d) B.A), x.map (toDisc l (BK.hf f X) bk.ρ₀) = ((l : ℕ) : Disc l (BK.hf f X) bk.ρ₀) ^ k • ε := by sorry
