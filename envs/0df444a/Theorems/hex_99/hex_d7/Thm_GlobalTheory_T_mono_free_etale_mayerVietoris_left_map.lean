-- Prove2me | Theorems.hex_99.hex_d7.Thm_GlobalTheory_T_mono_free_etale_mayerVietoris_left_map
-- name    : GlobalTheory.T.mono_free_etale_mayerVietoris_left_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:55:40.444391+00:00
-- url     : https://prove2.me/theorems/99d7ed7e-6338-53bc-8429-a9de61f4aa1f
-- title:
--   T: mono free etale mayer Vietoris left map
-- statement:
--   The T construction uses the mono free etale mayer Vietoris left map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoFreeEtaleMayerVietorisLeftMapStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonoFreeEtaleMayerVietorisLeftMapStatement.lean#L8-L9

import Mathlib
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoFreeEtaleMayerVietorisLeftMap
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_4a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoFreeEtaleMayerVietorisLeftMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mono_free_etale_mayerVietoris_left_map : ∀ (R : Type) [CommRing R] (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A'] (f : A), Mono (biprod.lift ((free R).map (yoneda.map (Spec.map (CommRingCat.ofHom (Localization.awayMap (algebraMap A A') f))))) (-(free R).map (yoneda.map (Spec.map (CommRingCat.ofHom (algebraMap A' (Localization.Away (algebraMap A A' f)))))))) := by sorry
