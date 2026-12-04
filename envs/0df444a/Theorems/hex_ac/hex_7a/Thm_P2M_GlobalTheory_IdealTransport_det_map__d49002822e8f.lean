-- Prove2me | Theorems.hex_ac.hex_7a.Thm_P2M_GlobalTheory_IdealTransport_det_map__d49002822e8f
-- name    : P2M_GlobalTheory_IdealTransport_det_map__d49002822e8f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:18:20.493193+00:00
-- url     : https://prove2.me/theorems/ac7ace20-f4d2-534d-bd9f-bad25642c75c
-- title:
--   P2 M Global Theory Ideal Transport det map  d49002822e8f: P2 M Global Theory Ideal Transport det map  d49002822e8f
-- statement:
--   The P2 M Global Theory Ideal Transport det map  d49002822e8f construction uses the P2 M Global Theory Ideal Transport det map  d49002822e8f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SpanImageLeOf.lean#L102-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SpanImageLeOf.lean#L102-L102

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
noncomputable section
open GlobalTheory GlobalTheory.IdealTransport
variable {E E' : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] (e : E ≃+* E')

theorem P2M_GlobalTheory_IdealTransport_det_map__d49002822e8f {n : ℕ} (A : Matrix (Fin n) (Fin n) E) : (A.map e).det = e A.det := by sorry

alias «GlobalTheory».«IdealTransport».«det_map'» := P2M_GlobalTheory_IdealTransport_det_map__d49002822e8f
