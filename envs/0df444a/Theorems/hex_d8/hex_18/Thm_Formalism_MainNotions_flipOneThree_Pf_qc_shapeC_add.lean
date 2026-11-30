-- Prove2me | Theorems.hex_d8.hex_18.Thm_Formalism_MainNotions_flipOneThree_Pf_qc_shapeC_add
-- name    : Formalism.MainNotions.flipOneThree.Pf.qc_shapeC_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:58:35.790679+00:00
-- url     : https://prove2.me/theorems/d81878cd-33b3-5ccd-bc59-ed9d980d364b
-- title:
--   Pf: qc shape C add
-- statement:
--   The Pf construction uses the qc shape C add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/InitialMinorLiftFirstEntry.lean#L162-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/InitialMinorLiftFirstEntry.lean#L162-L169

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

theorem Formalism.MainNotions.flipOneThree.Pf.qc_shapeC_add {r : ℕ} (c c' : ℕ) (β β' : Fin r → ℕ) :
    shapeC c β + shapeC c' β' = shapeC (c + c') (β + β') := by sorry
