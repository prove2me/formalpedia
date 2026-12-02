-- Prove2me | Theorems.hex_a6.hex_f8.Thm_GlobalTheory_EtC_MuTw_etaS_sec
-- name    : GlobalTheory.EtC.MuTw.etaS_sec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T14:05:10.519155+00:00
-- url     : https://prove2.me/theorems/a6f8a5cc-49ca-5fcc-bfd5-63457ccaefdc
-- title:
--   Mu Tw: eta S sec
-- statement:
--   The Mu Tw construction uses the eta S sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MuValInjective.lean#L149-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MuValInjective.lean#L149-L152

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_0c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveMultiplicativeGroupSectionsUnits
import Definitions.hex_54.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuValInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MuTw
variable (q : ℕ) [NeZero q]

theorem GlobalTheory.EtC.MuTw.etaS_sec (U : Scheme.{0}) (m : (twF q 1).obj Γ(U, ⊤)) :
    Sec.map (etaS q) (ofRings.sec (twF q 1) U m) = ((eta q).app Γ(U, ⊤)).hom m := by sorry
