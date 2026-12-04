-- Prove2me | Theorems.hex_77.hex_8d.Thm_GlobalTheory_FieldSize_totient_dvd_card_units_quot
-- name    : GlobalTheory.FieldSize.totient_dvd_card_units_quot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:53:07.842499+00:00
-- url     : https://prove2.me/theorems/778de04f-632a-5c75-8511-aec83ae8c129
-- title:
--   Field Size: totient dvd card units quot
-- statement:
--   The Field Size construction uses the totient dvd card units quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/TotientDvdCardUnitsQuot.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/TotientDvdCardUnitsQuot.lean#L11-L25

import Mathlib
import Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_IntUnit
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_JointQOfSmallField
import Definitions.hex_7c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TotientDvdCardUnitsQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldSize
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.Mem GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.FieldSize

theorem GlobalTheory.FieldSize.totient_dvd_card_units_quot (E : Type) [Field E] [NumberField E] (N : ℕ) (hN : 0 < N) :
    N.totient ∣ Nat.card (𝓞 E ⧸ Ideal.span {(N : 𝓞 E)})ˣ := by sorry
