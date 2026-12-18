-- Prove2me | Theorems.hex_cd.hex_d6.Thm_UpperTheory_TNZ_Grp_P_Tpow_summand_out
-- name    : UpperTheory.TNZ.Grp.P_Tpow.summand_out
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T11:13:19.776594+00:00
-- url     : https://prove2.me/theorems/cdd6507f-fc47-5863-8aac-742e8ce2b3c5
-- title:
--   P Tpow: summand out
-- statement:
--   The P Tpow construction uses the summand out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PTpow.lean#L247-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PTpow.lean#L247-L257

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_84.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PTpow
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out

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
variable {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V)

theorem UpperTheory.TNZ.Grp.P_Tpow.summand_out (ϖ : kˣ) (x : V) (hfix : ∀ h ∈ G.NO, π h x = x) (m : ℕ) (h : ↥G.NO) :
    π ((Quotient.out (QuotientGroup.mk h : ↥G.NO ⧸ G.zN ϖ m) : ↥G.NO) : GL (Fin n) k) (π (G.zEl ϖ ^ m) x) =
      π (h : GL (Fin n) k) (π (G.zEl ϖ ^ m) x) := by sorry
