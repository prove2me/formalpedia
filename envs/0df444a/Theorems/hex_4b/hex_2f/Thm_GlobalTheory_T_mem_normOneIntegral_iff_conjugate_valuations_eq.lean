-- Prove2me | Theorems.hex_4b.hex_2f.Thm_GlobalTheory_T_mem_normOneIntegral_iff_conjugate_valuations_eq
-- name    : GlobalTheory.T.mem_normOneIntegral_iff_conjugate_valuations_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T13:45:16.071351+00:00
-- url     : https://prove2.me/theorems/4b2fd474-b807-51d8-a1aa-9ae5ec8a787e
-- title:
--   T: mem norm One Integral iff conjugate valuations eq
-- statement:
--   The T construction uses the mem norm One Integral iff conjugate valuations eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemNormOneIntegralIffConjugateValuationsEqStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemNormOneIntegralIffConjugateValuationsEqStatement.lean#L10-L11

import Mathlib
import Definitions.hex_f9.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormOneIntegralIffConjugateValuationsEq
import Definitions.hex_fd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneFiniteAdeleDetClassOfIsDetLift
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_e5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormOneIntegralIffConjugateValuationsEqStatement
import Theorems.hex_88.hex_a6.Thm_GlobalTheory_Mem_host_cmData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FullDt ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_normOneIntegral_iff_conjugate_valuations_eq : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (x : Formalism.L2.Herm.unitaryOneFiniteAdeles (host_cmData R H)) (a : GlobalTheory.Mem.Chr.Ideles H.E), IsDetLift (host_cmData R H) x.1 a → ((x.1 ∈ Formalism.L2.Herm.IntegralUnitGroup (host_cmData R H)) ↔ ∀ w : HeightOneSpectrum (𝓞 H.E), Valued.v (compAt w a) = Valued.v (compAt (conjPrime₂ w) a)) := by sorry
