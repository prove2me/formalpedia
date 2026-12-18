-- Prove2me | Theorems.hex_66.hex_64.Thm_UpperTheory_TNZ_Grp_P_Tpow_finite_all
-- name    : UpperTheory.TNZ.Grp.P_Tpow.finite_all
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:51:04.869501+00:00
-- url     : https://prove2.me/theorems/666402ca-c610-5c68-bd1e-bd041de913b3
-- title:
--   P Tpow: finite all
-- statement:
--   The P Tpow construction uses the finite all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PTpow.lean#L230-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PTpow.lean#L230-L236

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_84.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PTpow
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_Tpow
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)

theorem UpperTheory.TNZ.Grp.P_Tpow.finite_all {ϖ : kˣ} (hϖ : IsUnif ϖ) (h1 : Finite (↥G.NO ⧸ G.zN ϖ 1)) (m : ℕ) :
    Finite (↥G.NO ⧸ G.zN ϖ m) := by sorry
