-- Prove2me | Theorems.hex_b3.hex_1b.Thm_PositivityTheory_Rg_Rs_count_exists_inf_bound
-- name    : PositivityTheory.Rg.Rs.count.exists_inf_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:17:43.122368+00:00
-- url     : https://prove2.me/theorems/b31b14dd-4ff6-56f3-a000-927f946a6ec1
-- title:
--   count: exists inf bound
-- statement:
--   The count construction uses the exists inf bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UnipotentVanishing/InfAtUnipInvEqZero.lean#L171-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UnipotentVanishing/InfAtUnipInvEqZero.lean#L171-L210

import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_f1.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNcardEntrywiseBoxLe
import Definitions.hex_c8.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdEntrywiseLe
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentMemFinset
import Definitions.hex_9f.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UnipotentVanishing_InfAtUnipInvEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
  GroundTheory.Automorphic.CuspidalSpectrum
open scoped NumberField.AdeleRing
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.count
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem PositivityTheory.Rg.Rs.count.exists_inf_bound (r : ℕ) {D : Set (UPos n r → 𝔸[K])} {Q : Set (AdelicGLn.AdelicGL K n)}
    (hD : IsCompact D) (hQ : IsCompact Q) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ t : ℝ, 0 ≤ t → ∀ X ∈ D, ∀ Y ∈ D, ∀ q ∈ Q, ∀ γ : GL (Fin n) K,
      AdelicGLn.diagonal K n γ = unipGL X * An.aR K n r t * q * (An.aR K n r t)⁻¹ * (unipGL Y)⁻¹ →
      ∀ i j, ∀ w : InfinitePlace K, w ((γ : Matrix (Fin n) (Fin n) K) i j) ≤
        β * (if (i : ℕ) < r ∧ r ≤ (j : ℕ) then Real.exp t else 1) := by sorry
