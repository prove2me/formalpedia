-- Prove2me | Theorems.hex_6c.hex_17.Thm_GlobalTheory_CayleyBlock_coeff_dList_of_nodup
-- name    : GlobalTheory.CayleyBlock.coeff_dList_of_nodup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T18:52:52.296184+00:00
-- url     : https://prove2.me/theorems/6c17f046-842a-50c5-a636-ab8d0de85d54
-- title:
--   Cayley Block: coeff d List of nodup
-- statement:
--   The Cayley Block construction uses the coeff d List of nodup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffComposedPartialDerivListOfNodup.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffComposedPartialDerivListOfNodup.lean#L13-L28

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_da.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockGraph
import Definitions.hex_2b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffComposedPartialDerivListOfNodup
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.PGsh GlobalTheory.CayleyBlock
open GlobalTheory GlobalTheory.CayleyBlock

theorem GlobalTheory.CayleyBlock.coeff_dList_of_nodup {σ : Type} [DecidableEq σ] (l : List σ) (hl : l.Nodup) (m : σ →₀ ℕ)
    (hm : ∀ v ∈ l, m v = 0) (G : MvPolynomial σ ℂ) :
    coeff m (dList l G) = coeff (m + (l.map fun v => Finsupp.single v 1).sum) G := by sorry
