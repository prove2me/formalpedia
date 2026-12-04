-- Prove2me | Theorems.hex_54.hex_69.Thm_GlobalTheory_GO_ChRoot_eN_mem
-- name    : GlobalTheory.GO.ChRoot.eN_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:14:32.971036+00:00
-- url     : https://prove2.me/theorems/54699213-6af1-57d9-abef-be98da1b458f
-- title:
--   Ch Root: e N mem
-- statement:
--   The Ch Root construction uses the e N mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntAtNatCast.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntAtNatCast.lean#L31-L37

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.ChRoot
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
variable [StarRing E]

theorem GlobalTheory.GO.ChRoot.eN_mem {N i : ℕ} : Loc.eN E N i ∈ stdAt E N P := by sorry
