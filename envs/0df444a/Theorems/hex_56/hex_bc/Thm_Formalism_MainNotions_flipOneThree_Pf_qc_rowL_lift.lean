-- Prove2me | Theorems.hex_56.hex_bc.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_rowL_lift
-- name    : Formalism.MainNotions.flipOneThree.Pf.qc_rowL_lift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:58:34.796071+00:00
-- url     : https://prove2.me/theorems/56bcc191-bde7-57f7-b8b8-17d2cddca6aa
-- title:
--   Pf: qc row L lift
-- statement:
--   The Pf construction uses the qc row L lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/InitialMinorLiftFirstEntry.lean#L151-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/InitialMinorLiftFirstEntry.lean#L151-L160

import Definitions.hex_02.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DerivativeRepresentation
import Definitions.hex_08.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_InitialMinorLiftFirstEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.qc_rowL_lift (A : Type) [CommRing A] (r s : ℕ) (hs' : s + 1 ≤ r + 1 + 1) (I : Fin s → Fin r) :
    RowA (Fin.last (r + 1)) (initMinor A (qcLiftI I) hs') 0 := by sorry
