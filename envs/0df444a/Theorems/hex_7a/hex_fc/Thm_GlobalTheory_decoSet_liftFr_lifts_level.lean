-- Prove2me | Theorems.hex_7a.hex_fc.Thm_GlobalTheory_decoSet_liftFr_lifts_level
-- name    : GlobalTheory.decoSet_liftFr_lifts_level
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:39.391258+00:00
-- url     : https://prove2.me/theorems/7afc1f4a-9a4e-5d1e-8ef2-49e4b2ee6da0
-- title:
--   Global Theory: deco Set lift Fr lifts level
-- statement:
--   The Global Theory construction uses the deco Set lift Fr lifts level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DecorationLiftStdLatticeReduction.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DecorationLiftStdLatticeReduction.lean#L9-L14

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_08.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecorationLiftStdLatticeReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open GlobalTheory

theorem GlobalTheory.decoSet_liftFr_lifts_level :
    ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ) (ST SG : Finset (HeightOneSpectrum (𝓞 E)))
      (d : DecoSet E n ST SG) (w : SG),
      (∀ x, d.1.liftFr w x ∈ d.1.at w.1 ↔ x ∈ stdAt E n w.1) ∧
        ∀ x ∈ stdAt E n w.1, d.1.be w (d.1.liftFr w x) = redV w.1 x := by sorry
