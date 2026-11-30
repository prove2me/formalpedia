-- Prove2me | Theorems.hex_b6.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_isMultiHomog_X_pow_afc2fd70958c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_isMultiHomog_X_pow_afc2fd70958c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:08:33.63439+00:00
-- url     : https://prove2.me/theorems/b6e63073-b213-568d-ae20-9479a31f7cf5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech is Multi Homog X pow afc2fd70958c: P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech is Multi Homog X pow afc2fd70958c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech is Multi Homog X pow afc2fd70958c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Line Cech is Multi Homog X pow afc2fd70958c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/LiftModelLineInhabitant.lean#L96-L100

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.LineCech
noncomputable section
variable (S : Type) [CommRing S]
variable {S}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_isMultiHomog_X_pow_afc2fd70958c (i : Fin 2) (j : ℕ) :
    IsMultiHomog (ι := L) (Xc S i ^ j) (fun _ => j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LineCech».«isMultiHomog_X_pow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_isMultiHomog_X_pow_afc2fd70958c
