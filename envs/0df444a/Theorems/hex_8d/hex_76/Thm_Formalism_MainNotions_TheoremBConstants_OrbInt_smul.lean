-- Prove2me | Theorems.hex_8d.hex_76.Thm_Formalism_MainNotions_TheoremBConstants_OrbInt_smul
-- name    : Formalism.MainNotions.TheoremBConstants.OrbInt_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:49:44.399131+00:00
-- url     : https://prove2.me/theorems/8d76706f-414f-5cb9-94ea-eb057eb13ab2
-- title:
--   Theorem BConstants: Orb Int smul
-- statement:
--   The Theorem BConstants construction uses the Orb Int smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L227-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/TheoremBConstants.lean#L227-L234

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
variable {k r : ℕ}

theorem Formalism.MainNotions.TheoremBConstants.OrbInt_smul (L : LocBessel k r) (c : ℂ) (F : Mx k r → (L.Wq →L[ℂ] L.Wp)) (g : Mx k r)
    (ν : Measure (PairSp k r)) : OrbInt L (fun x => c • F x) g ν = c • OrbInt L F g ν := by sorry
