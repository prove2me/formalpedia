-- Prove2me | Theorems.hex_72.hex_6e.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_scalar_frame_w_zero_exists
-- name    : Formalism.L2.SG.RealObj.InfCut.ProductExactness.scalar_frame_w_zero_exists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:47:03.203496+00:00
-- url     : https://prove2.me/theorems/726e2d78-368c-5735-8db5-b6e99b299168
-- title:
--   Product Exactness: scalar frame w zero exists
-- statement:
--   The Product Exactness construction uses the scalar frame w zero exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFrameWZeroExists.lean#L146-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFrameWZeroExists.lean#L146-L227

import Mathlib
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_c2.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFrameWZeroExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
variable {n r : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.ProductExactness.scalar_frame_w_zero_exists (k : ℕ) (e p : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (T : ℝ)
    (hdim : n = 2 * r + 1 + k) (hk : 1 ≤ k) (hsig : (Finset.univ.filter fun i => ε i = false).card = r + 1)
    (hee : ∀ a b, hJ ε (e a) (e b) = 0) (hep : ∀ a b, hJ ε (e a) (p b) = if a = b then 1 else 0)
    (hpp : ∀ a b, hJ ε (p a) (p b) = 0) (hez : ∀ a, hJ ε (e a) z = 0) (hzp : ∀ b, hJ ε z (p b) = 0)
    (hzz : hJ ε z z = -(T : ℂ)) (hT : 0 < T) :
    ∃ w, hJ ε w w = 1 ∧ (∀ a, hJ ε (e a) w = 0) ∧ (∀ a, hJ ε (p a) w = 0) ∧ hJ ε z w = 0 := by sorry
