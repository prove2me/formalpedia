-- Prove2me | Theorems.hex_6f.hex_c8.Thm_UpperTheory_V_Ws_adSp_val
-- name    : UpperTheory.V.Ws.adSp_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:39:48.758348+00:00
-- url     : https://prove2.me/theorems/6fc82ec3-204a-568d-97c8-ea714dd8d2ae
-- title:
--   Ws: ad Sp val
-- statement:
--   The Ws construction uses the ad Sp val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdjointMemSp4.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdjointMemSp4.lean#L59-L60

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_85.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ContinuousCoboundaries2
import Definitions.hex_d2.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointMemSp4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws
variable {Γ k : Type} [Group Γ] [CommRing k]

theorem UpperTheory.V.Ws.adSp_val (r : Γ →* M4 k) (h : ∀ g, ∃ ν, IsGSp ν (r g)) (s : Γ) (Y : sp4 k) :
    (adSp r h s Y).1 = r s * Y.1 * r s⁻¹ := by sorry
