-- Prove2me | Theorems.hex_c6.hex_13.Thm_GlobalTheory_T_satakeParameterGL_star_eq_inv_of_unitarisable
-- name    : GlobalTheory.T.satakeParameterGL_star_eq_inv_of_unitarisable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:17:43.957195+00:00
-- url     : https://prove2.me/theorems/c61343a7-49ec-504b-a3f4-b558bbed7870
-- title:
--   T: satake Parameter GL star eq inv of unitarisable
-- statement:
--   The T construction uses the satake Parameter GL star eq inv of unitarisable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SatakeParameterGLStarEqInvOfUnitarisableStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SatakeParameterGLStarEqInvOfUnitarisableStatement.lean#L6-L7

import Mathlib
import Definitions.hex_72.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterGLStarEqInvOfUnitarisable
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_67.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterGLStarEqInvOfUnitarisableStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU GlobalTheory.LFun
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.satakeParameterGL_star_eq_inv_of_unitarisable : ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V) (x : V) (B : Multiset ℂˣ), GlobalTheory.LGrp.IsUnitarisable ρ → IsSatVecGL w ρ x B → B.map star = B.map (·⁻¹) := by sorry
