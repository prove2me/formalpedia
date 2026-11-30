-- Prove2me | Theorems.hex_4c.hex_b0.Thm_UpperTheory_V_Fr_PF_artin_rees
-- name    : UpperTheory.V.Fr.PF.artin_rees
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:18.934022+00:00
-- url     : https://prove2.me/theorems/4cb0f404-a0fa-4280-9f61-58f7a683a4d4
-- title:
--   PF: artin rees
-- statement:
--   The PF construction uses the artin rees property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EntryMod.lean#L161-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EntryMod.lean#L161-L186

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

theorem UpperTheory.V.Fr.PF.artin_rees {G C K : Type} [TopologicalSpace G] [CommRing C] [IsNoetherianRing C] [Field K] [Algebra C K]
    (I : Ideal C) (N : Submodule C K) {y : K} (hy : y ≠ 0)
    (hN : ∀ x ∈ N, ∃ c, algebraMap C K c = y * x) (f : G → K) (hf : ∀ g, f g ∈ N) (c : G → C) (hc : AdicCont I c)
    (hcf : ∀ g, algebraMap C K (c g) = y * f g) :
    N.FG ∧ ∀ m : ℕ, IsLocallyConstant fun g => (I ^ m • N).mkQ (f g) := by sorry
