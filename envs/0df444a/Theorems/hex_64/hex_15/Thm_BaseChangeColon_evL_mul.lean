-- Prove2me | Theorems.hex_64.hex_15.Thm_BaseChangeColon_evL_mul
-- name    : BaseChangeColon.evL_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:24:34.133796+00:00
-- url     : https://prove2.me/theorems/64150fa5-7b2c-4920-a6fa-ba6585b75731
-- title:
--   Base Change Colon: ev L mul
-- statement:
--   The Base Change Colon construction uses the ev L mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L45-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/ProdMapToMultiset.lean#L45-L58

import Mathlib
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open BaseChangeColon
noncomputable section
variable {σ σ' G : Type}

theorem BaseChangeColon.evL_mul (n : List G → ℝ) (hp : ∀ l l', l.Perm l' → n l = n l') (cls : σ → G)
    (H P : MvPolynomial σ ℝ) (Q : List G) :
    evL (fun μ => n ((μ.toMultiset.map cls).toList ++ Q)) (H * P) =
      evL (fun μ => evL (fun ν => n ((ν.toMultiset.map cls).toList ++
        ((μ.toMultiset.map cls).toList ++ Q))) H) P := by sorry
