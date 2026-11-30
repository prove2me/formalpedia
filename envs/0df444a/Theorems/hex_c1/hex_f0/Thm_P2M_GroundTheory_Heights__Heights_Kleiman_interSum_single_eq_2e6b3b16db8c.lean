-- Prove2me | Theorems.hex_c1.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_interSum_single_eq_2e6b3b16db8c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_interSum_single_eq_2e6b3b16db8c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:43:56.346722+00:00
-- url     : https://prove2.me/theorems/c1f04cb4-4393-4e1a-9d5d-40ed8114d2ce
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman inter Sum single eq 2e6b3b16db8c: P2 M Ground Theory Heights  Heights Kleiman inter Sum single eq 2e6b3b16db8c
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman inter Sum single eq 2e6b3b16db8c construction uses the P2 M Ground Theory Heights  Heights Kleiman inter Sum single eq 2e6b3b16db8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PFibreHilbertFlat.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PFibreHilbertFlat.lean#L15-L23

import Mathlib
import Definitions.hex_f1.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsFibreHilbertFlat
import Definitions.hex_bd.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsFibreSectionsFlat
import Definitions.hex_35.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExtendTwist
import Definitions.hex_44.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PFibreHilbertFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w

theorem P2M_GroundTheory_Heights__Heights_Kleiman_interSum_single_eq_2e6b3b16db8c {R : Type*} [CommRing R] {Ω : Type w} [Field Ω] [Algebra R Ω] {N : ℕ}
    {x : Fin (N + 1) → Ω} (pp : Ideal (Poly R N)) (L : SubSystem R x Ω) (c : ℕ) :
    interSum pp ![L] c = restrLen pp (L.twist (twistSys R x (c : ℤ))) - restrLen pp (twistSys R x (c : ℤ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«interSum_single_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_interSum_single_eq_2e6b3b16db8c
