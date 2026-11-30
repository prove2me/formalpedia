-- Prove2me | Theorems.hex_9a.hex_8a.Thm_P2M_RH_GlobalTheory_PolyRealU_eq_of_entry_cde653c18a5fa51d
-- name    : P2M_RH_GlobalTheory_PolyRealU_eq_of_entry_cde653c18a5fa51d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:27:10.670893+00:00
-- url     : https://prove2.me/theorems/9a8acefa-2f6e-58fa-875d-01300804c8aa
-- title:
--   P2 M RH Global Theory Poly Real U eq of entry cde653c18a5fa51d: P2 M RH Global Theory Poly Real U eq of entry cde653c18a5fa51d
-- statement:
--   The P2 M RH Global Theory Poly Real U eq of entry cde653c18a5fa51d construction uses the P2 M RH Global Theory Poly Real U eq of entry cde653c18a5fa51d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryCoordinateAlgebraDense.lean#L56-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryCoordinateAlgebraDense.lean#L56-L64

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

theorem P2M_RH_GlobalTheory_PolyRealU_eq_of_entry_cde653c18a5fa51d {x y : infU E n} (h : ∀ τ i j, (cEmb τ x.1).val i j = (cEmb τ y.1).val i j) : x = y := by sorry

alias «GlobalTheory».«PolyRealU».«eq_of_entry» := P2M_RH_GlobalTheory_PolyRealU_eq_of_entry_cde653c18a5fa51d
