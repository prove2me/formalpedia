-- Prove2me | Theorems.hex_9b.hex_dc.Thm_GlobalTheory_KapCong_mem_GLint_of_entries
-- name    : GlobalTheory.KapCong.mem_GLint_of_entries
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T18:57:16.733757+00:00
-- url     : https://prove2.me/theorems/9bdcc783-d79a-590d-8dbc-33c884e95237
-- title:
--   Kap Cong: mem GLint of entries
-- statement:
--   The Kap Cong construction uses the mem GLint of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackLatticeStableIffPrincipalCongruence.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackLatticeStableIffPrincipalCongruence.lean#L11-L21

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_5d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackLatticeStableIffPrincipalCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.KapCong

theorem GlobalTheory.KapCong.mem_GLint_of_entries {L : Type} [Field L] {n : ℕ} {O : Subring L} {x : GL (Fin n) L}
    (h1 : ∀ i j, x.1 i j ∈ O) (h2 : ∀ i j, (x⁻¹).1 i j ∈ O) : x ∈ GLint (Fin n) O := by sorry
