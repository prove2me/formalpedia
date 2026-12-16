-- Prove2me | Theorems.hex_61.hex_7f.Thm_GlobalTheory_PlaceSum_mem_finite_residueChar_eq
-- name    : GlobalTheory.PlaceSum.mem_finite_residueChar_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:51:59.738317+00:00
-- url     : https://prove2.me/theorems/617f5a4a-f68b-5f67-886f-4ac8dead04a7
-- title:
--   Place Sum: mem finite residue Char eq
-- statement:
--   The Place Sum construction uses the mem finite residue Char eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteSetResidueLogBound.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteSetResidueLogBound.lean#L55-L57

import Mathlib
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_5b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSetResidueLogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.PlaceSum
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.PlaceSum.mem_finite_residueChar_eq {p : ℕ} (hp : p.Prime) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ (finite_mulSupport_adicAbv_natCast (F := F) hp).toFinset ↔ resP v = p := by sorry
