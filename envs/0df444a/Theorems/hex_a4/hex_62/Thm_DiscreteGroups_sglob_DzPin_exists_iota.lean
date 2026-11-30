-- Prove2me | Theorems.hex_a4.hex_62.Thm_DiscreteGroups_sglob_DzPin_exists_iota
-- name    : DiscreteGroups.sglob.DzPin.exists_iota
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:27:46.437535+00:00
-- url     : https://prove2.me/theorems/a4621094-3e8c-4c95-a10a-da76ba5fd1d3
-- title:
--   Dz Pin: exists iota
-- statement:
--   The Dz Pin construction uses the exists iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzPinB.lean#L26-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzPinB.lean#L26-L43

import Mathlib
import Definitions.hex_2c.hex_ef.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinA
import Definitions.hex_ac.hex_2c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickTeich
import Definitions.hex_a6.hex_78.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Polynomial
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzPin

theorem DiscreteGroups.sglob.DzPin.exists_iota (L : Type) [Field L] [NumberField L] (p : ℕ) [hp : Fact p.Prime]
    (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal] (hpQ : (p : 𝓞 L) ∈ Q) {N : ℕ} {μ : 𝓞 L}
    (hμ : IsPrimitiveRoot μ N) (hNQ : (N : 𝓞 L) ∉ Q) (K : Type) [Field K] [Fintype K]
    [Algebra (ZMod p) K] (hK : Fintype.card K = N + 1) : Nonempty (K →+* 𝓞 L ⧸ Q) := by sorry
