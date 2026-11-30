-- Prove2me | Theorems.hex_4b.hex_9f.Thm_P2M_GlobalTheory_IntegralFinAdele_pow_apply__71f0fa13c1e5
-- name    : P2M_GlobalTheory_IntegralFinAdele_pow_apply__71f0fa13c1e5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:14:15.347161+00:00
-- url     : https://prove2.me/theorems/4b9f4933-fcd7-5291-81f0-bed5e2522602
-- title:
--   P2 M Global Theory Integral Fin Adele pow apply  71f0fa13c1e5: P2 M Global Theory Integral Fin Adele pow apply  71f0fa13c1e5
-- statement:
--   The P2 M Global Theory Integral Fin Adele pow apply  71f0fa13c1e5 construction uses the P2 M Global Theory Integral Fin Adele pow apply  71f0fa13c1e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IntegralFiniteAdeleCompactClosedMultiples.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IntegralFiniteAdeleCompactClosedMultiples.lean#L25-L29

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.IntegralFinAdele
variable (F : Type) [Field F] [NumberField F]

theorem P2M_GlobalTheory_IntegralFinAdele_pow_apply__71f0fa13c1e5 (a : FiniteAdeleRing (𝓞 F) F) (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    (a ^ n) v = a v ^ n := by sorry

alias «GlobalTheory».«IntegralFinAdele».«pow_apply'» := P2M_GlobalTheory_IntegralFinAdele_pow_apply__71f0fa13c1e5
