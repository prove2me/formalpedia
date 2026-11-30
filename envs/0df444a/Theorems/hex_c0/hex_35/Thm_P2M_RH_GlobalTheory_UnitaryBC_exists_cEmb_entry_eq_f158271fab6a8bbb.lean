-- Prove2me | Theorems.hex_c0.hex_35.Thm_P2M_RH_GlobalTheory_UnitaryBC_exists_cEmb_entry_eq_f158271fab6a8bbb
-- name    : P2M_RH_GlobalTheory_UnitaryBC_exists_cEmb_entry_eq_f158271fab6a8bbb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:11.47819+00:00
-- url     : https://prove2.me/theorems/c035bed0-81f8-5d21-905a-f2c2dfac5237
-- title:
--   P2 M RH Global Theory Unitary BC exists c Emb entry eq f158271fab6a8bbb: P2 M RH Global Theory Unitary BC exists c Emb entry eq f158271fab6a8bbb
-- statement:
--   The P2 M RH Global Theory Unitary BC exists c Emb entry eq f158271fab6a8bbb construction uses the P2 M RH Global Theory Unitary BC exists c Emb entry eq f158271fab6a8bbb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsConjPolynomialDefiniteUnitaryRational.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsConjPolynomialDefiniteUnitaryRational.lean#L19-L27

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_59.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjPolynomialDefiniteUnitaryRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.UnitaryBC

theorem P2M_RH_GlobalTheory_UnitaryBC_exists_cEmb_entry_eq_f158271fab6a8bbb {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {γ : UA E n}
    (hγ : γ ∈ ratU E n) {k : UA E n} (hk : cInf k = cInf γ) (i j : Fin n) :
    ∃ x : E, ∀ τ : E →+* ℂ, (cEmb τ k).val i j = τ x := by sorry

alias «GlobalTheory».«UnitaryBC».«exists_cEmb_entry_eq» := P2M_RH_GlobalTheory_UnitaryBC_exists_cEmb_entry_eq_f158271fab6a8bbb
