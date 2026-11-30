-- Prove2me | Theorems.hex_6a.hex_fe.Thm_Formalism_L2_SG_TriangularProducts_prod_tri
-- name    : Formalism.L2.SG.TriangularProducts.prod_tri
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:47:20.931267+00:00
-- url     : https://prove2.me/theorems/6afe1954-f3a2-484a-b1c5-6321bb34ba75
-- title:
--   Triangular Products: prod tri
-- statement:
--   The Triangular Products construction uses the prod tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/TriangularProducts.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/TriangularProducts.lean#L25-L33

import Mathlib
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_79.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TriangularProducts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TriangularProducts

theorem Formalism.L2.SG.TriangularProducts.prod_tri {M : Type*} [CommMonoid M] (s : ℕ) (f : ℕ × ℕ → M) :
    ∏ q ∈ ((range s) ×ˢ (range s)).filter (fun q => q.1 < q.2), f q = ∏ b ∈ range s, ∏ a ∈ range b, f (a, b) := by sorry
