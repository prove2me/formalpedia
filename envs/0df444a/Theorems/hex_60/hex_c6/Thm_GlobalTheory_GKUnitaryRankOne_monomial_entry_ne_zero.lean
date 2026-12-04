-- Prove2me | Theorems.hex_60.hex_c6.Thm_GlobalTheory_GKUnitaryRankOne_monomial_entry_ne_zero
-- name    : GlobalTheory.GKUnitaryRankOne.monomial_entry_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:56:00.879311+00:00
-- url     : https://prove2.me/theorems/60c68511-e4c2-5c7d-8299-b09960ce15d7
-- title:
--   GKUnitary Rank One: monomial entry ne zero
-- statement:
--   The GKUnitary Rank One construction uses the monomial entry ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalVectorValueUnitaryRankOneGindikinKarpel.lean#L99-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SphericalVectorValueUnitaryRankOneGindikinKarpel.lean#L99-L104

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_b9.hex_85.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawa
import Definitions.hex_b5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalVectorValueUnitaryRankOneGindikinKarpel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
open GlobalTheory GlobalTheory.GKUnitaryRankOne
variable {L : Type} [Field L]

theorem GlobalTheory.GKUnitaryRankOne.monomial_entry_ne_zero {n : ℕ} {t : Equiv.Perm (Fin n)} {Y : GL (Fin n) L} (hY : IsWeylRep t Y)
    (i : Fin n) : (Y : Matrix (Fin n) (Fin n) L) i (t⁻¹ i) ≠ 0 := by sorry
