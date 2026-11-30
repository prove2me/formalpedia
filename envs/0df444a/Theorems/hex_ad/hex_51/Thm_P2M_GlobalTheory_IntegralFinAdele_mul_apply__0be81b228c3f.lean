-- Prove2me | Theorems.hex_ad.hex_51.Thm_P2M_GlobalTheory_IntegralFinAdele_mul_apply__0be81b228c3f
-- name    : P2M_GlobalTheory_IntegralFinAdele_mul_apply__0be81b228c3f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:44:11.638734+00:00
-- url     : https://prove2.me/theorems/ad51d3e9-4454-4b13-8755-a81c79cac83e
-- title:
--   P2 M Global Theory Integral Fin Adele mul apply  0be81b228c3f: P2 M Global Theory Integral Fin Adele mul apply  0be81b228c3f
-- statement:
--   The P2 M Global Theory Integral Fin Adele mul apply  0be81b228c3f construction uses the P2 M Global Theory Integral Fin Adele mul apply  0be81b228c3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IntegralFiniteAdeleCompactClosedMultiples.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IntegralFiniteAdeleCompactClosedMultiples.lean#L22-L23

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

theorem P2M_GlobalTheory_IntegralFinAdele_mul_apply__0be81b228c3f (a b : FiniteAdeleRing (𝓞 F) F) (v : HeightOneSpectrum (𝓞 F)) :
    (a * b) v = a v * b v := by sorry

alias «GlobalTheory».«IntegralFinAdele».«mul_apply'» := P2M_GlobalTheory_IntegralFinAdele_mul_apply__0be81b228c3f
