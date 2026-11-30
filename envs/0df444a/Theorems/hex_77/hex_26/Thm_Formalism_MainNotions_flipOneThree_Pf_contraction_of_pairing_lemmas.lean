-- Prove2me | Theorems.hex_77.hex_26.Thm_Formalism_MainNotions_flipOneThree_Pf_contraction_of_pairing_lemmas
-- name    : Formalism.MainNotions.flipOneThree.Pf.contraction_of_pairing_lemmas
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:58:59.208894+00:00
-- url     : https://prove2.me/theorems/77266704-d75e-5462-a4b0-5129d307fdb4
-- title:
--   Pf: contraction of pairing lemmas
-- statement:
--   The Pf construction uses the contraction of pairing lemmas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ContractionOfPairingLemmas.lean#L9-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ContractionOfPairingLemmas.lean#L9-L173

import Definitions.hex_75.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_NuOfLoZero
import Definitions.hex_23.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ContractionOfPairingLemmas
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

theorem Formalism.MainNotions.flipOneThree.Pf.contraction_of_pairing_lemmas (hPh : QPh) (hSC : SubCoeffP) (hSM : SubMapP) (hSR : SubRowP) (hLC : LamCoeffP) (hLE : LamEquivP)
    (hLM : LamMulP) (hLV : LamEvalP) (hMem : LamMemP) (hMu : SubMuP) (hTop : TopLineP) (hLift : LiftP) (hDD : DetDivP)
    (hIC : IntCapP) (hHw : HwMulP) : ContractionStandardLattice := by sorry
