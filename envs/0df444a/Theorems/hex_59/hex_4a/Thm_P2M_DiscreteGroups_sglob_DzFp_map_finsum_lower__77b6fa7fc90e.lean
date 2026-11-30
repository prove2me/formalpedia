-- Prove2me | Theorems.hex_59.hex_4a.Thm_P2M_DiscreteGroups_sglob_DzFp_map_finsum_lower__77b6fa7fc90e
-- name    : P2M_DiscreteGroups_sglob_DzFp_map_finsum_lower__77b6fa7fc90e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:14:59.663778+00:00
-- url     : https://prove2.me/theorems/594ab117-78ce-5a78-ae40-0f76dc34963c
-- title:
--   P2 M Discrete Groups sglob Dz Fp map finsum lower  77b6fa7fc90e: P2 M Discrete Groups sglob Dz Fp map finsum lower  77b6fa7fc90e
-- statement:
--   The P2 M Discrete Groups sglob Dz Fp map finsum lower  77b6fa7fc90e construction uses the P2 M Discrete Groups sglob Dz Fp map finsum lower  77b6fa7fc90e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpSum.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFpSum.lean#L99-L101

import Mathlib
import Definitions.hex_ea.hex_7e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpSupp
import Definitions.hex_ef.hex_5b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpVec
import Definitions.hex_56.hex_ae.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpSum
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
variable {k : Type} [Field k] [Fintype k] [DecidableEq k] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem P2M_DiscreteGroups_sglob_DzFp_map_finsum_lower__77b6fa7fc90e {m : ℕ} (f : V →ₗ[ℂ] V) (F : lowB k m → V) : f (∑ᶠ b, F b) = ∑ᶠ b, f (F b) := by sorry

alias «DiscreteGroups».«sglob».«DzFp».«map_finsum_lower'» := P2M_DiscreteGroups_sglob_DzFp_map_finsum_lower__77b6fa7fc90e
