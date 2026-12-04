-- Prove2me | Theorems.hex_5a.hex_77.Thm_PositivityTheory_Rg_Rs_count_exists_fin_bound
-- name    : PositivityTheory.Rg.Rs.count.exists_fin_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:17:45.146467+00:00
-- url     : https://prove2.me/theorems/5a774bf0-fdc7-5a38-8780-d165eed980b1
-- title:
--   count: exists fin bound
-- statement:
--   The count construction uses the exists fin bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UnipotentVanishing/InfAtUnipInvEqZero.lean#L62-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UnipotentVanishing/InfAtUnipInvEqZero.lean#L62-L87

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

theorem PositivityTheory.Rg.Rs.count.exists_fin_bound (r : ℕ) {D : Set (UPos n r → 𝔸[K])} {Q : Set (AdelicGLn.AdelicGL K n)}
    (hD : IsCompact D) (hQ : IsCompact Q) :
    ∃ 𝒦 : Set (FiniteAdeleRing (𝓞 K) K), IsCompact 𝒦 ∧ ∀ t : ℝ, ∀ X ∈ D, ∀ Y ∈ D, ∀ q ∈ Q,
      ∀ γ : GL (Fin n) K,
      AdelicGLn.diagonal K n γ = unipGL X * An.aR K n r t * q * (An.aR K n r t)⁻¹ * (unipGL Y)⁻¹ →
      ∀ i j, algebraMap K (FiniteAdeleRing (𝓞 K) K) ((γ : Matrix (Fin n) (Fin n) K) i j) ∈ 𝒦 := by sorry
