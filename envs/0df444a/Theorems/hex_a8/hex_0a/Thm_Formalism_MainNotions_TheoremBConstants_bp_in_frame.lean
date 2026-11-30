-- Prove2me | Theorems.hex_a8.hex_0a.Thm_Formalism_MainNotions_TheoremBConstants_bp_in_frame
-- name    : Formalism.MainNotions.TheoremBConstants.bp_in_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:49:43.582126+00:00
-- url     : https://prove2.me/theorems/a80a6406-e913-5cb0-a29e-df7aac541d36
-- title:
--   Theorem BConstants: bp in frame
-- statement:
--   The Theorem BConstants construction uses the bp in frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L139-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L139-L190

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds

theorem Formalism.MainNotions.TheoremBConstants.bp_in_frame (D : D7) (Ch Cg Cgf Cf Cb : ℝ)
    (Near : (Fin (2 * D.R.rS + D.R.k + 1) → ℝ) → (Fin (2 * D.R.rS + D.R.k + 1) → ℝ) → Prop)
    (hFr : FrameBesselBound D Cgf Cf) (hBp : BpAll D Ch Cg Cb Near)
    (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ)
    (f : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp)) (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ)
    (ka b : ℝ) (hL : LocOk D Ch Cg L lam0 ka b ka) (hN : Near L.lam lam0) (hgap : GapFr D Cgf L.ε L.lam)
    (hf : IsKFinCoefH L.σ f) (hsec : IsSection D.R.k D.R.rS L.z L.z' μsec)
    (γ : Point ℂ (D.R.rS + 1)) (hG : Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ ≠ 0) :
    ENNReal.ofReal (ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ) * orbSq L f γ ≤
      ENNReal.ofReal (FrC D Cf ka * (b ^ (Cb * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 4) *
        (max 1 (1 / (GsC D ka * Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ))) ^
          (Cb * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2))) * jNorm2 L f μsec := by sorry
