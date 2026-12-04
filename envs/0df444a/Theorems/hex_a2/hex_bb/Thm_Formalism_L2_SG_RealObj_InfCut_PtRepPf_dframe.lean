-- Prove2me | Theorems.hex_a2.hex_bb.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_dframe
-- name    : Formalism.L2.SG.RealObj.InfCut.PtRepPf.dframe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:44:42.980421+00:00
-- url     : https://prove2.me/theorems/a2bbf96c-37c1-57d6-bfc4-fe275c4969c8
-- title:
--   Pt Rep Pf: dframe
-- statement:
--   The Pt Rep Pf construction uses the dframe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfD.lean#L18-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfD.lean#L18-L266

import Mathlib
import Definitions.hex_8a.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfC
import Definitions.hex_42.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.PtRepPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ}

theorem Formalism.L2.SG.RealObj.InfCut.PtRepPf.dframe (A B : Fr ε r k) (he : B.e = A.e) (i0 : Fin k) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (hZ : IsUnit Z.det)
    (hlt : A.T * B.T * ‖(Z⁻¹ *ᵥ Pi.single (Fin.last r) 1) (Fin.last r)‖ ^ 2 < 1)
    (g : Formalism.REAL.UJ ε) (y : Fin (r + 1) → Fin n → ℂ) (t : Fin (r + 1) → ℂ) (σ : ℝ) (hσ : 0 < σ)
    (htc : t ⬝ᵥ (Z⁻¹ *ᵥ Pi.single (Fin.last r) 1) = σ)
    (hgf : ∀ b, uMat g *ᵥ fam B.e B.z b = y b) (hgw : ∀ i, i ≠ i0 → uMat g *ᵥ B.wb i = A.wb i)
    (hp1 : ∀ a b, hJ ε (fam A.e A.z a) (y b) = Z a b)
    (hp4 : ∀ i b, hJ ε (A.wb i) (y b) = if i = i0 then t b else 0)
    (sc : ℝ) (hsc : 0 < sc) :
    ∃ φ : ℂ, star φ * φ = 1 ∧
      IsDFrame ε (famSc sc A.e A.z) (famSc sc A.e B.z) (uMat g) (uMat g⁻¹) A.wb B.wb i0 i0 1
        (Matrix.diagonal fun i => if i = i0 then φ else 1) := by sorry
