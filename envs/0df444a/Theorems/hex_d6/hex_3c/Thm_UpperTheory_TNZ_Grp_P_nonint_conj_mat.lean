-- Prove2me | Theorems.hex_d6.hex_3c.Thm_UpperTheory_TNZ_Grp_P_nonint_conj_mat
-- name    : UpperTheory.TNZ.Grp.P_nonint.conj_mat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:58:21.132635+00:00
-- url     : https://prove2.me/theorems/d63c6a41-5894-5a16-9d2c-258d85830be3
-- title:
--   P nonint: conj mat
-- statement:
--   The P nonint construction uses the conj mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PNonint.lean#L244-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PNonint.lean#L244-L275

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_67.hex_83.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PNonint
import Theorems.hex_57.hex_a1.Thm_GlobalTheory_ChooseForms_single
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_NewPrime_IsChar_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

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
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_nonint
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem UpperTheory.TNZ.Grp.P_nonint.conj_mat {n : ℕ} (y : GL (Fin n) k) (p q : Fin n) (t : k) :
    ((y⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) *
        (1 + vecMulVec (Pi.single q t) fun i => ((y⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) p i) *
        (y : Matrix (Fin n) (Fin n) k) =
      1 + vecMulVec (fun i => t * ((y⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) i q) (Pi.single p 1) := by sorry
