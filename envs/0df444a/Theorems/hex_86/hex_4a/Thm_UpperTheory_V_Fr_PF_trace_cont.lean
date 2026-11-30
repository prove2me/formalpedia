-- Prove2me | Theorems.hex_86.hex_4a.Thm_UpperTheory_V_Fr_PF_trace_cont
-- name    : UpperTheory.V.Fr.PF.trace_cont
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:08.799897+00:00
-- url     : https://prove2.me/theorems/864a1a7d-bf55-5fe6-91ec-a5cf5f82c2be
-- title:
--   PF: trace cont
-- statement:
--   The PF construction uses the trace cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EntryMod.lean#L50-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EntryMod.lean#L50-L71

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Fr UpperTheory.V.Fr.PF
variable {G C K : Type} [Monoid G] [CommRing C] [CommRing K] [Algebra C K] {n : ℕ}
  (r : G →* Matrix (Fin n) (Fin n) K)
variable {r}

theorem UpperTheory.V.Fr.PF.trace_cont [TopologicalSpace G] [ContinuousMul G] (I : Ideal C) (t : G → C) (hc : AdicCont I t)
    (ht : ∀ g, algebraMap C K (t g) = (r g).trace) {m : Matrix (Fin n) (Fin n) K}
    (hm : m ∈ Submodule.span C (Set.range r)) :
    ∃ c : G → C, AdicCont I c ∧ ∀ g, algebraMap C K (c g) = (m * r g).trace := by sorry
