-- Prove2me | Theorems.hex_53.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_col_chain_b184569646f5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_col_chain_b184569646f5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:49.701585+00:00
-- url     : https://prove2.me/theorems/53c688c7-f026-470d-97b9-956c96c9952a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Double Cech col chain b184569646f5: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Double Cech col chain
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Double Cech col chain b184569646f5 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Double Cech col chain b184569646f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/UpdateEraseSubset.lean#L296-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/UpdateEraseSubset.lean#L296-L304

import Mathlib
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreMore
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAltSucc
import Definitions.hex_db.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisFurther
import Definitions.hex_5f.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDSq
import Definitions.hex_03.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_UpdateEraseSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {Ω : Type} [Field Ω] [Algebra F Ω] {N : ℕ} {x : Fin (N + 1) → Ω} {y : (Σ k, ι k) → Ω}
  {M : Kleiman.Chart x → (∀ k, Finset (ι k)) → Submodule F Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_col_chain_b184569646f5 (hMJ : ∀ (J J' : Kleiman.Chart x) I, J.1 ⊆ J'.1 → M J I ≤ M J' I)
    (hMI : ∀ J (I I' : ∀ k, Finset (ι k)), (∀ k, I k ⊆ I' k) → CellMeets y I' → M J I ≤ M J I')
    {B : (∀ k, Finset (ι k)) → Submodule F Ω} (hB : ∀ I, ¬ CellMeets y I → B I = ⊥)
    (hcol0 : ∀ I : ∀ k, Finset (ι k), (∀ k, (I k).Nonempty) → CellMeets y I → ∀ J, B I ≤ M J I)
    (hBm : ∀ I I' : ∀ k, Finset (ι k), (∀ k, (I k).Nonempty) → (∀ k, (I' k).Nonempty) → (∀ k, I k ⊆ I' k) →
      CellMeets y I' → B I ≤ B I') (q : ℕ) :
    (DoubleCech.colAug y B M hB hcol0 (q + 1)).comp (DoubleCech.dC y B hBm q) =
      (DoubleCech.hD y M hMI q 0).comp (DoubleCech.colAug y B M hB hcol0 q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«DoubleCech».«col_chain» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_DoubleCech_col_chain_b184569646f5
