-- Prove2me | Theorems.hex_bd.hex_14.Thm_DiscreteGroups_sglob_DzType_algebraMap_norm_eq_pow
-- name    : DiscreteGroups.sglob.DzType.algebraMap_norm_eq_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:27:37.538199+00:00
-- url     : https://prove2.me/theorems/bd146cb5-45c0-419b-aa4b-a75d364e7887
-- title:
--   Dz Type: algebra Map norm eq pow
-- statement:
--   The Dz Type construction uses the algebra Map norm eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalFin.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGalFin.lean#L32-L36

import Mathlib
import Definitions.hex_9b.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType

theorem DiscreteGroups.sglob.DzType.algebraMap_norm_eq_pow {g n : ℕ} [Fact g.Prime] {K : Type} [Field K] [Algebra (ZMod g) K]
    (hK : Nat.card K = g ^ n) (x : K) :
    algebraMap (ZMod g) K (Algebra.norm (ZMod g) x) = x ^ ((g ^ n - 1) / (g - 1)) := by sorry
