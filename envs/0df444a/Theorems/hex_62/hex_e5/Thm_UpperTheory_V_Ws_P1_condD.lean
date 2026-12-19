-- Prove2me | Theorems.hex_62.hex_e5.Thm_UpperTheory_V_Ws_P1_condD
-- name    : UpperTheory.V.Ws.P1.condD
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:45:47.247466+00:00
-- url     : https://prove2.me/theorems/62e51efc-b075-5933-8fd8-59a2688e155a
-- title:
--   P1: cond D
-- statement:
--   The P1 construction uses the cond D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ProjectiveLineFlags/CondDRoots.lean#L18-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ProjectiveLineFlags/CondDRoots.lean#L18-L54

import Definitions.hex_b7.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ProjectiveLineFlags_PsPair
import Definitions.hex_32.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ResidualChains_RtFacts
import Definitions.hex_aa.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ProjectiveLineFlags_CoefRes
import Definitions.hex_de.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ProjectiveLineFlags_TowerGal
import Definitions.hex_49.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ProjectiveLineFlags_CondDRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp

theorem UpperTheory.V.Ws.P1.condD :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c) (T : Tower D), T.Fit → T.Deep → ∀ (c' : Coef l) (h : c.O ≤ c'.O) (K : Link T c' h), ∃ i j, ∀ n : ℕ, 0 < n → n ≤ 4 → (K.r.chib i / K.r.chib j) ^ n ≠ 1 := by sorry
