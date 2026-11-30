-- Prove2me | Theorems.hex_61.hex_67.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_sumR
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.th_sumR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:27:15.449261+00:00
-- url     : https://prove2.me/theorems/61674475-d0b4-5d21-b3f0-4edee8bd890f
-- title:
--   Pf: th sum R
-- statement:
--   The Pf construction uses the th sum R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TripleSumComm.lean#L38-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TripleSumComm.lean#L38-L64

import Definitions.hex_2a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThLinKConst
import Definitions.hex_2a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TripleSumComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lamF altF)
variable {p : ℕ} [hp : Fact p.Prime] {n' r0 r1 : ℕ} {K' : Type} [Field K'] [Algebra (K0 p) K']
set_option maxHeartbeats 200000

theorem Formalism.MainNotions.FormalGroupSystem.Pf.th_sumR {ν : ℕ} (w1 w2 : Fin ν → WW p) (P Q : Finset (Fin n'))
    (hQ : ∀ t' ∈ Q, posAdd t' 1 ∈ P)
    (hD : ∀ t ∈ P, ∀ t' ∈ Q, ∑ r, Aw K' (w1 r) t.val * Aw K' (w2 r) (t'.val + 1) = if t = posAdd t' 1 then 1 else 0)
    (S : Fin n' → MvPowerSeries (Zidx n' r0 r1) K') :
    ∑ r, (∑ t ∈ P, MvPowerSeries.C (Aw K' (w1 r) t.val) * S t) *
        (∑ t' ∈ Q, MvPowerSeries.C (Aw K' (w2 r) (t'.val + 1)) * S t' ^ p) =
      ∑ t' ∈ Q, S t' ^ p * S (posAdd t' 1) := by sorry
