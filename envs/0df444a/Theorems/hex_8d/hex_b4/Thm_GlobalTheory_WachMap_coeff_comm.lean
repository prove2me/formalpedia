-- Prove2me | Theorems.hex_8d.hex_b4.Thm_GlobalTheory_WachMap_coeff_comm
-- name    : GlobalTheory.WachMap.coeff_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:13:59.274491+00:00
-- url     : https://prove2.me/theorems/8db4a22b-6efa-599f-952b-6ccaaa6c859d
-- title:
--   Wach Map: coeff comm
-- statement:
--   The Wach Map construction uses the coeff comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWachModuleMapMatrixReductionComm.lean#L56-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWachModuleMapMatrixReductionComm.lean#L56-L74

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_3c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachRingFactsUnramifiedLevelOneStatement
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWachModuleMapMatrixReductionComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
open GlobalTheory GlobalTheory.WachMap

theorem GlobalTheory.WachMap.coeff_comm {R M M' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {S' : Submodule R M'} {n n' : ℕ} (e : Fin n → M) (b' : Module.Basis (Fin n') R S')
    (g : M →+ M') (u : M →+ M) (u' : M' →+ M') (σ : R → R) (hg : ∀ (a : R) x, g (a • x) = a • g x)
    (hu' : ∀ (a : R) x, u' (a • x) = σ a • u' x) (hc : ∀ x, g (u x) = u' (g x))
    (p : Fin n → Fin n → R) (p' : Fin n' → Fin n' → R) (A : Fin n' → Fin n → R)
    (hp : ∀ k, u (e k) = ∑ m, p m k • e m) (hp' : ∀ k, u' (b' k : M') = ∑ m, p' m k • (b' m : M'))
    (hA : ∀ k, g (e k) = ∑ m, A m k • (b' m : M')) (j : Fin n') (k : Fin n) :
    ∑ m, p m k * A j m = ∑ m, σ (A m k) * p' j m := by sorry
