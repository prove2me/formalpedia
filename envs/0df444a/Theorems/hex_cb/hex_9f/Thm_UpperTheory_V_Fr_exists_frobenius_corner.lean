-- Prove2me | Theorems.hex_cb.hex_9f.Thm_UpperTheory_V_Fr_exists_frobenius_corner
-- name    : UpperTheory.V.Fr.exists_frobenius_corner
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:18:08.323806+00:00
-- url     : https://prove2.me/theorems/cb9f5f59-3223-5bc9-afb2-e17740c8a3e0
-- title:
--   Fr: exists frobenius corner
-- statement:
--   The Fr construction uses the exists frobenius corner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/ExistsFrobeniusCorner.lean#L39-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/ExistsFrobeniusCorner.lean#L39-L88

import Definitions.hex_fe.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CornerUnits
import Definitions.hex_d2.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FrobeniusCornerOrderSkips
import Definitions.hex_de.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ExistsFrobeniusCorner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.exists_frobenius_corner :
    ∀ {l : ℕ} [Fact l.Prime] {k : Type} [Field k] {F : Frame l k} {K : Type} [CommRing K] (ρ : NRep F 3 K), (∀ g i j, Odd (w 3 i - w 3 j) → ρ.r g i j = 0) → CornerUnits ρ → ∃ σ : NRep F 2 K, IsCorner ρ σ := by sorry
