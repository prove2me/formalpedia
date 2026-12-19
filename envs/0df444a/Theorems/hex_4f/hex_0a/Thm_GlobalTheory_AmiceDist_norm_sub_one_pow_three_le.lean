-- Prove2me | Theorems.hex_4f.hex_0a.Thm_GlobalTheory_AmiceDist_norm_sub_one_pow_three_le
-- name    : GlobalTheory.AmiceDist.norm_sub_one_pow_three_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T15:21:58.608765+00:00
-- url     : https://prove2.me/theorems/4f0ae6f5-2764-597a-aa6a-c6a489d60955
-- title:
--   Amice Dist: norm sub one pow three le
-- statement:
--   The Amice Dist construction uses the norm sub one pow three le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormSubOnePowThreeLe.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormSubOnePowThreeLe.lean#L71-L76

import Mathlib
import Definitions.hex_6a.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsDirichletCharacterSmoothed
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapPadicIntQbarContinuous
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col
open GlobalTheory GlobalTheory.AmiceDist
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.AmiceDist.norm_sub_one_pow_three_le {r : ℕ} {z : Qbar l} (hz : z ^ (l ^ r) = 1) :
    ‖z - 1‖ ^ (l ^ (3 * r)) ≤ ‖((l : ℕ) : Qbar l) ^ (2 * r)‖ := by sorry
