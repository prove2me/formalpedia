-- Prove2me | Theorems.hex_82.hex_6d.Thm_Formalism_MainNotions_TheoremBConstants_jNorm2_le_one_of_alt
-- name    : Formalism.MainNotions.TheoremBConstants.jNorm2_le_one_of_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:49:44.077138+00:00
-- url     : https://prove2.me/theorems/826d61e0-52dc-5a30-a448-c5c73a03d096
-- title:
--   Theorem BConstants: j Norm2 le one of alt
-- statement:
--   The Theorem BConstants construction uses the j Norm2 le one of alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L284-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L284-L299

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

theorem Formalism.MainNotions.TheoremBConstants.jNorm2_le_one_of_alt (D : D7) (L : LocBessel D.R.k D.R.rS) (F : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp))
    (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ)
    (h : jNorm2 L F μsec = 1 ∨
      (∀ q : (Fin D.R.rS → ℂ) × ℂ, InBig L q → L.J F (bigCell D.R.k D.R.rS q.1 (μsec q.2)) = 0)) :
    jNorm2 L F μsec ≤ 1 := by sorry
