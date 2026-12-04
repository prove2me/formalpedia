-- Prove2me | Theorems.hex_4c.hex_66.Thm_Formalism_MainNotions_TestSideCounting_V_flat_supported
-- name    : Formalism.MainNotions.TestSideCounting.V_flat_supported
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:49:05.992355+00:00
-- url     : https://prove2.me/theorems/4c667752-3623-58f4-9c00-e281dc5754d4
-- title:
--   Test Side Counting: V flat supported
-- statement:
--   The Test Side Counting construction uses the V flat supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/VFlatSupported.lean#L42-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/VFlatSupported.lean#L42-L65

import Definitions.hex_f9.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DualWeylZeroConst
import Definitions.hex_44.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_VFlatSupported
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.MainNotions.G.LatticeSystems (lb_D lb_D_det)

theorem Formalism.MainNotions.TestSideCounting.V_flat_supported {Kf : Type} [Field Kf] {n' m : ℕ} (TT : Finset (Fin n')) (d : Fin n' → ℕ)
    (hd0 : ∀ s, s ∉ TT → d s = 0) :
    ∀ y ∈ Vsp Kf (flW (m := m) d), y ∈ supported Kf {v : Fin n' × (Fin (m + 1) × Fin (m + 1)) | v.1 ∈ TT} := by sorry
