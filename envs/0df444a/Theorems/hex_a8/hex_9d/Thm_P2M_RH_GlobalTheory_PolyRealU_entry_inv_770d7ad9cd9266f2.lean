-- Prove2me | Theorems.hex_a8.hex_9d.Thm_P2M_RH_GlobalTheory_PolyRealU_entry_inv_770d7ad9cd9266f2
-- name    : P2M_RH_GlobalTheory_PolyRealU_entry_inv_770d7ad9cd9266f2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:27:12.835426+00:00
-- url     : https://prove2.me/theorems/a89d7dc5-c8e5-5775-add1-0ad1999e2f9a
-- title:
--   P2 M RH Global Theory Poly Real U entry inv 770d7ad9cd9266f2: P2 M RH Global Theory Poly Real U entry inv 770d7ad9cd9266f2
-- statement:
--   The P2 M RH Global Theory Poly Real U entry inv 770d7ad9cd9266f2 construction uses the P2 M RH Global Theory Poly Real U entry inv 770d7ad9cd9266f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryCoordinateAlgebraDense.lean#L43-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryCoordinateAlgebraDense.lean#L43-L54

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_00.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitsAlgebraMap
import Definitions.hex_10.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousOfMem
import Definitions.hex_36.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryCoordinateAlgebraDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.PolyRealU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem P2M_RH_GlobalTheory_PolyRealU_entry_inv_770d7ad9cd9266f2 (τ : E →+* ℂ) (x : UA E n) (i j : Fin n) :
    (cEmb τ x⁻¹).val i j = star ((cEmb τ x).val j i) := by sorry

alias «GlobalTheory».«PolyRealU».«entry_inv» := P2M_RH_GlobalTheory_PolyRealU_entry_inv_770d7ad9cd9266f2
