-- Prove2me | Theorems.hex_c0.hex_81.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_coneAdjoinQ_matAct_eq_886133ce8e1b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_coneAdjoinQ_matAct_eq_886133ce8e1b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:22:59.584423+00:00
-- url     : https://prove2.me/theorems/c081d03b-19d2-5466-9c75-663ec64b4783
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Krull Dim Mat Act cone Adjoin Q mat Act eq 886133ce8e1b: P2 M Ground Theory Heights  Heights Hilbert Samuel Krull Dim Mat Act cone Adjoin Q mat Act e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Krull Dim Mat Act cone Adjoin Q mat Act eq 886133ce8e1b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Krull Dim Mat Act cone Adjoin Q mat Act eq 886133ce8e1b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKrullDimMatAct.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKrullDimMatAct.lean#L35-L41

import Mathlib
import Definitions.hex_24.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKrullDimMatAct
import Definitions.hex_c2.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_IsAlgebraicAdjoinRangeIff
import Definitions.hex_de.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStA
import Definitions.hex_ae.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKrullDimMatAct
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
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.KrullDimMatAct
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_coneAdjoinQ_matAct_eq_886133ce8e1b {B : Matrix J J ℚ} (hB : IsInvMat B) (x : J → Ω) :
    coneAdjoinQ (matAct B x) = coneAdjoinQ x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KrullDimMatAct».«coneAdjoinQ_matAct_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KrullDimMatAct_coneAdjoinQ_matAct_eq_886133ce8e1b
