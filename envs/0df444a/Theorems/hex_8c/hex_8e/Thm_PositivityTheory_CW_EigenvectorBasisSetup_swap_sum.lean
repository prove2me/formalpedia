-- Prove2me | Theorems.hex_8c.hex_8e.Thm_PositivityTheory_CW_EigenvectorBasisSetup_swap_sum
-- name    : PositivityTheory.CW.EigenvectorBasisSetup.swap_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T08:50:27.286137+00:00
-- url     : https://prove2.me/theorems/8c8ed968-61ac-4c39-bfef-595526aacc86
-- title:
--   Eigenvector Basis Setup: swap sum
-- statement:
--   The Eigenvector Basis Setup construction uses the swap sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/OrthonormalEigenbasisOfBasic.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/OrthonormalEigenbasisOfBasic.lean#L36-L44

import Definitions.hex_b1.hex_ee.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_FunctionalCalculusLaws
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_4f.hex_e6.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_OrthonormalEigenbasisOfBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset ReciprocityTheory.ChartRestriction.DS
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.EigenvectorBasisSetup
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem PositivityTheory.CW.EigenvectorBasisSetup.swap_sum {M : Type*} [AddCommMonoid M] (ε : Fin n → Bool) (f g : Fin n → Fin n → M) :
    (∑ a, ∑ b, if ε b = ε a then f a b else g a b) =
      ∑ a, ∑ b, if ε b = ε a then f b a else g b a := by sorry
