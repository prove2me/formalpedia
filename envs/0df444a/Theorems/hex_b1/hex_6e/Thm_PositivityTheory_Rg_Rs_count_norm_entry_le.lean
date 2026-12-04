-- Prove2me | Theorems.hex_b1.hex_6e.Thm_PositivityTheory_Rg_Rs_count_norm_entry_le
-- name    : PositivityTheory.Rg.Rs.count.norm_entry_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:34:59.97807+00:00
-- url     : https://prove2.me/theorems/b16e1e49-3276-5e51-a884-7af348d3c1b0
-- title:
--   count: norm entry le
-- statement:
--   The count construction uses the norm entry le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UnipotentVanishing/InfAtUnipInvEqZero.lean#L89-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UnipotentVanishing/InfAtUnipInvEqZero.lean#L89-L151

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

theorem PositivityTheory.Rg.Rs.count.norm_entry_le (w : InfinitePlace K) (U q V : AdelicGLn.AdelicGL K n) (x : Fin n → ℝ)
    {β₁ β₂ β₃ L : ℝ} (i j : Fin n)
    (h1 : ∀ a b, ‖(infAt w U : Matrix (Fin n) (Fin n) w.Completion) a b‖ ≤ β₁)
    (h2 : ∀ a b, ‖(infAt w q : Matrix (Fin n) (Fin n) w.Completion) a b‖ ≤ β₂)
    (h3 : ∀ a b, ‖(infAt w V : Matrix (Fin n) (Fin n) w.Completion) a b‖ ≤ β₃)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hL0 : 0 ≤ L)
    (hL : ∀ l m, (infAt w U : Matrix (Fin n) (Fin n) w.Completion) i l ≠ 0 →
      (infAt w V : Matrix (Fin n) (Fin n) w.Completion) m j ≠ 0 → Real.exp (x l) / Real.exp (x m) ≤ L) :
    ‖(infAt w (U * An.tor K x * q * (An.tor K x)⁻¹ * V) : Matrix (Fin n) (Fin n) w.Completion) i j‖ ≤
      (n : ℝ) ^ 2 * (β₁ * (L * β₂) * β₃) := by sorry
