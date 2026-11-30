-- Prove2me | Theorems.hex_d7.hex_ef.Thm_DiscreteGroups_sglob_DzFp_vanish_perm
-- name    : DiscreteGroups.sglob.DzFp.vanish_perm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:02:49.222939+00:00
-- url     : https://prove2.me/theorems/d7effa7a-5a2d-58dd-bee5-513d74917f24
-- title:
--   Dz Fp: vanish perm
-- statement:
--   The Dz Fp construction uses the vanish perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpSupp.lean#L19-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpSupp.lean#L19-L53

import Mathlib
import Definitions.hex_cf.hex_c5.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpMat
import Definitions.hex_ea.hex_7e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpSupp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands DiscreteGroups.sglob.DzRed
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFp
variable {k : Type} [Field k]

theorem DiscreteGroups.sglob.DzFp.vanish_perm {k' : ℕ} (ψ : AddChar k Circle) (hψ : ψ ≠ 1) (W : GL (Fin (k' + 1)) k → ℂ)
    (h1 : ∀ u ∈ unipB k (Fin (k' + 1)), ∀ x, W (u * x) = (((ψ (superDiag u))⁻¹ : Circle) : ℂ) * W x)
    (h2 : ∀ b ∈ lowB k (k' + 1), ∀ x, W (x * b) = W x)
    (π : Equiv.Perm (Fin (k' + 1))) (hπ : π ≠ 1) (b : GL (Fin (k' + 1)) k) (hb : b ∈ lowB k (k' + 1)) :
    W (GroundTheory.Automorphic.permGL k π * b) = 0 := by sorry
