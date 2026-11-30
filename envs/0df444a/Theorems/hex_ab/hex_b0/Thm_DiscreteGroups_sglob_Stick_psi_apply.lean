-- Prove2me | Theorems.hex_ab.hex_b0.Thm_DiscreteGroups_sglob_Stick_psi_apply
-- name    : DiscreteGroups.sglob.Stick.psi_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:36:17.212757+00:00
-- url     : https://prove2.me/theorems/abb0bf14-9bd5-5ea1-b66e-48a95960bc29
-- title:
--   Stick: psi apply
-- statement:
--   The Stick construction uses the psi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValBasic.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickValBasic.lean#L22-L25

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open IsDedekindDomain

theorem DiscreteGroups.sglob.Stick.psi_apply (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Algebra (ZMod p) k] {A : Type*}
    [CommRing A] (ζ : A) (hζ : ζ ^ p = 1) (x : k) :
    psi p k ζ hζ x = ζ ^ (Algebra.trace (ZMod p) k x).val := by sorry
