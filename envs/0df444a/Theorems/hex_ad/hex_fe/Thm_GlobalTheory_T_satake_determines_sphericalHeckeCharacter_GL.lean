-- Prove2me | Theorems.hex_ad.hex_fe.Thm_GlobalTheory_T_satake_determines_sphericalHeckeCharacter_GL
-- name    : GlobalTheory.T.satake_determines_sphericalHeckeCharacter_GL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:47:33.844211+00:00
-- url     : https://prove2.me/theorems/adfe3614-f127-5dda-914e-8f937a00e372
-- title:
--   T: satake determines spherical Hecke Character GL
-- statement:
--   The T construction uses the satake determines spherical Hecke Character GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SatakeDeterminesSphericalHeckeCharacterGLStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SatakeDeterminesSphericalHeckeCharacterGLStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_4d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGLStatement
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

theorem GlobalTheory.T.satake_determines_sphericalHeckeCharacter_GL : ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) (B : Multiset ℂˣ), ∀ φ ∈ Hecke ℂ (KGL w n), ∃ z : ℂ, ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V) (x : V), IsSatVecGL w ρ x B → heckeVec ρ (KGL w n) φ x = z • x := by sorry
