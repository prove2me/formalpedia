-- Prove2me | Theorems.hex_85.hex_4b.Thm_DiscreteGroups_sglob_DzPin_nm_eq
-- name    : DiscreteGroups.sglob.DzPin.nm_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:26:47.176016+00:00
-- url     : https://prove2.me/theorems/854bd193-7b50-5581-8aea-52c500faf73c
-- title:
--   Dz Pin: nm eq
-- statement:
--   The Dz Pin construction uses the nm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzPinB.lean#L156-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzPinB.lean#L156-L174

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

theorem DiscreteGroups.sglob.DzPin.nm_eq {g : ℕ} [hg : Fact g.Prime] {n : ℕ} {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod g) K] (hK : Fintype.card K = g ^ n) (Ω : Kˣ →* ℂˣ) (m : ℕ) :
    ((Ω.comp (Units.map (algebraMap (ZMod g) K).toMonoidHom)) ^ m).comp
        (Units.map (Algebra.norm (ZMod g) : K →* ZMod g)) = Ω ^ ((g ^ n - 1) / (g - 1) * m) := by sorry
