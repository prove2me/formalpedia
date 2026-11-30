-- Prove2me | Theorems.hex_5c.hex_39.Thm_DiscreteGroups_sglob_DzFp_supp
-- name    : DiscreteGroups.sglob.DzFp.supp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:03:22.555985+00:00
-- url     : https://prove2.me/theorems/5c3997b0-8dc4-5927-8336-91183a4bc21a
-- title:
--   Dz Fp: supp
-- statement:
--   The Dz Fp construction uses the supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpSupp.lean#L55-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpSupp.lean#L55-L105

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

theorem DiscreteGroups.sglob.DzFp.supp {m : ℕ} (ψ : AddChar k Circle) (hψ : ψ ≠ 1) (W : GL (Fin m) k → ℂ)
    (h1 : ∀ u ∈ unipB k (Fin m), ∀ x, W (u * x) = (((ψ (superDiag u))⁻¹ : Circle) : ℂ) * W x)
    (h2 : ∀ b ∈ lowB k m, ∀ x, W (x * b) = W x) (x : GL (Fin m) k) (hx : W x ≠ 0) :
    ∃ u ∈ unipB k (Fin m), ∃ b ∈ lowB k m, x = u * b := by sorry
