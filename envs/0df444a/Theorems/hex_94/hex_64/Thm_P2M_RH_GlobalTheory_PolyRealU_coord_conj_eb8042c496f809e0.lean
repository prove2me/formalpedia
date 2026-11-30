-- Prove2me | Theorems.hex_94.hex_64.Thm_P2M_RH_GlobalTheory_PolyRealU_coord_conj_eb8042c496f809e0
-- name    : P2M_RH_GlobalTheory_PolyRealU_coord_conj_eb8042c496f809e0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:27:10.660684+00:00
-- url     : https://prove2.me/theorems/94648dae-a7bd-5ff8-a17b-75ab9b4b2610
-- title:
--   P2 M RH Global Theory Poly Real U coord conj eb8042c496f809e0: P2 M RH Global Theory Poly Real U coord conj eb8042c496f809e0
-- statement:
--   The P2 M RH Global Theory Poly Real U coord conj eb8042c496f809e0 construction uses the P2 M RH Global Theory Poly Real U coord conj eb8042c496f809e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryCoordinateAlgebraDense.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryCoordinateAlgebraDense.lean#L31-L41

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

theorem P2M_RH_GlobalTheory_PolyRealU_coord_conj_eb8042c496f809e0 (τ : E →+* ℂ) (z : Cinf E) : coord (ComplexEmbedding.conjugate τ) z = star (coord τ z) := by sorry

alias «GlobalTheory».«PolyRealU».«coord_conj» := P2M_RH_GlobalTheory_PolyRealU_coord_conj_eb8042c496f809e0
