-- Prove2me | Theorems.hex_8a.hex_00.Thm_GlobalTheory_T_finite_H1_of_finite_crossed_homs
-- name    : GlobalTheory.T.finite_H1_of_finite_crossed_homs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:33:00.724002+00:00
-- url     : https://prove2.me/theorems/8a00e64f-799f-5c0e-a2a3-15874721db59
-- title:
--   T: finite H1 of finite crossed homs
-- statement:
--   The T construction uses the finite H1 of finite crossed homs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteH1OfFiniteCrossedHomsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteH1OfFiniteCrossedHomsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_4c.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1OfFiniteCrossedHoms
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_73.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1OfFiniteCrossedHomsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain CategoryTheory GroundTheory.ProfCoh ReciprocityTheory.Gal Formalism.ConjugateSelfDual
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_H1_of_finite_crossed_homs : ∀ (k G : Type) [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (A : Rep.{0} k G) [IsDiscreteRep A], {f : G → A.V | IsLocallyConstant f ∧ ∀ g h : G, f (g * h) = f g + A.ρ g (f h)}.Finite → Finite (cohomology A 1) := by sorry
