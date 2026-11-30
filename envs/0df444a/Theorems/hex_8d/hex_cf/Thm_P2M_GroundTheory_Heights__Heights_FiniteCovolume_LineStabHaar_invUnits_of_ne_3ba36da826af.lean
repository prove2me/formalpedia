-- Prove2me | Theorems.hex_8d.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineStabHaar_invUnits_of_ne_3ba36da826af
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineStabHaar_invUnits_of_ne_3ba36da826af
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:16:16.988378+00:00
-- url     : https://prove2.me/theorems/8dcf3f04-2790-5b25-bb94-1ba8458d567c
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume Line Stab Haar inv Units of ne 3ba36da826af: P2 M Ground Theory Heights  Heights Finite Covolume Line Stab Haar inv Units of ne 3ba36da826af
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume Line Stab Haar inv Units of ne 3ba36da826af construction uses the P2 M Ground Theory Heights  Heights Finite Covolume Line Stab Haar inv Units of ne 3ba36da826af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLineStabHaar.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PLineStabHaar.lean#L24-L27

import Mathlib
import Definitions.hex_da.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsLineStabHaar
import Definitions.hex_72.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsSemidirectHaar
import Definitions.hex_00.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsUnitsInvHaar
import Definitions.hex_47.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsTorusEmbedding
import Definitions.hex_5a.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsLineEigenvalue
import Definitions.hex_c2.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsTorusModulus
import Definitions.hex_6d.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PLineStabHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [NumberField E] [IsTotallyComplex E]

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineStabHaar_invUnits_of_ne_3ba36da826af {b : InfinitePlace E → ℂ} (hb : ∀ w, b w ≠ 0) :
    _root_.GroundTheory.Heights₂.Heights.FiniteCovolume.LineStabHaar.invUnits b = fun w => (Units.mk0 (b w) (hb w))⁻¹ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«LineStabHaar».«invUnits_of_ne» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_LineStabHaar_invUnits_of_ne_3ba36da826af
