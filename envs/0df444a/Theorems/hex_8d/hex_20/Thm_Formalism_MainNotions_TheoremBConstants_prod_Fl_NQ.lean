-- Prove2me | Theorems.hex_8d.hex_20.Thm_Formalism_MainNotions_TheoremBConstants_prod_Fl_NQ
-- name    : Formalism.MainNotions.TheoremBConstants.prod_Fl_NQ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:49:32.763339+00:00
-- url     : https://prove2.me/theorems/8d201670-7ab1-51a4-b322-b67c838219b8
-- title:
--   Theorem BConstants: prod Fl NQ
-- statement:
--   The Theorem BConstants construction uses the prod Fl NQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L623-L634
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L623-L634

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
variable (D : D7)

theorem Formalism.MainNotions.TheoremBConstants.prod_Fl_NQ (v : D.what₂.Tau) (γ : Point D.host.E (D.R.rS + 1)) (A : ℕ) (p : ℝ) :
    ∏ l, Fl D v γ l ^ NQ D A p l =
      (∏ l, Fl D v γ l) ^ (2 + ⌈p⌉₊) * Fl D v γ (Fin.last D.R.rS) ^ ((A + 1) / 2 + ⌈p⌉₊) := by sorry
