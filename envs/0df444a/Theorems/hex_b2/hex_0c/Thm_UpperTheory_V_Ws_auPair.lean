-- Prove2me | Theorems.hex_b2.hex_0c.Thm_UpperTheory_V_Ws_auPair
-- name    : UpperTheory.V.Ws.auPair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T13:03:02.855075+00:00
-- url     : https://prove2.me/theorems/b20c80a3-9bf8-51dc-b5fa-e62da6eba2ef
-- title:
--   Ws: au Pair
-- statement:
--   The Ws construction uses the au Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AutomorphicCharacters/PairJAdj.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AutomorphicCharacters/PairJAdj.lean#L17-L29

import Definitions.hex_1a.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_IsAlgClosureField
import Definitions.hex_0f.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AutomorphicCharacters_PairJAdj
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_49.hex_d1.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_transpose
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_a5.hex_82.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_transpose
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp

theorem UpperTheory.V.Ws.auPair :
    ∀ {k Γ : Type} [Field k] [Group Γ] (r : Γ →* M4 k) (μ : Γ →* kˣ), (∀ g, IsGSp (μ g : k) (r g)) → ∀ c : Γ, ∃ P : GL (Fin 4) k, ∀ s : Γ, (r s).transpose * (P : M4 k) * r (c * s * c⁻¹) = (μ s : k) • (P : M4 k) := by sorry
