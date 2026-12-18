-- Prove2me | Theorems.hex_ca.hex_cf.Thm_P2M_UpperTheory_TNZ_Grp_P_lamMul___ne_zero_5f76879527de
-- name    : P2M_UpperTheory_TNZ_Grp_P_lamMul___ne_zero_5f76879527de
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:58:42.960737+00:00
-- url     : https://prove2.me/theorems/cacf0d39-dae0-5a55-91d5-4a73fa43cdd6
-- title:
--   P2 M Upper Theory TNZ Grp P lam Mul   ne zero 5f76879527de: P2 M Upper Theory TNZ Grp P lam Mul   ne zero 5f76879527de
-- statement:
--   The P2 M Upper Theory TNZ Grp P lam Mul   ne zero 5f76879527de construction uses the P2 M Upper Theory TNZ Grp P lam Mul   ne zero 5f76879527de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PLamMul.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PLamMul.lean#L40-L44

import Mathlib
import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_28.hex_83.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PLamMul
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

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
open UpperTheory.TNZ.Grp.P_lamMul
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)

theorem P2M_UpperTheory_TNZ_Grp_P_lamMul___ne_zero_5f76879527de (hU : ModulusOnUnitsProp G) (hB : CompactConductorBoundProp G) {g : GL (Fin n) k} (hg : g ∈ G.JSet)
    (a : Fin G.s) : G.Δ a g ≠ 0 := by sorry

alias «UpperTheory».«TNZ».«Grp».«P_lamMul».«Δ_ne_zero» := P2M_UpperTheory_TNZ_Grp_P_lamMul___ne_zero_5f76879527de
