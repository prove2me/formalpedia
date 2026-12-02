-- Prove2me | Theorems.hex_6d.hex_1a.Thm_GlobalTheory_EtC_cup_supp
-- name    : GlobalTheory.EtC.cup_supp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:27:08.383779+00:00
-- url     : https://prove2.me/theorems/6d1a1a51-e9b2-584f-86ae-5a933fb61fde
-- title:
--   Et C: cup supp
-- statement:
--   The Et C construction uses the cup supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CupProductEqZeroOfVanishingOnCover.lean#L93-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CupProductEqZeroOfVanishingOnCover.lean#L93-L128

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_31.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupEqClassOfIsAWStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_57.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleModuleSheafMapMonoEpiIsoStatement
import Definitions.hex_7a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsBasic
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceSimplicesOverSubCompositeStatement
import Definitions.hex_35.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupProductEqZeroOfVanishingOnCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.cup_supp (R : Type) [CommRing R] {I J K : Cx R} (μ : Pair I J K) (hI : ∀ s, Injective (I.X s))
    (hJ : ∀ s, Injective (J.X s)) {U V E : Spc} (f : U ⟶ E) (g : V ⟶ E) (hc : Cover2 R f g) {n m k : ℤ}
    (hk : n + m = k) (a : CohomologyClass ((chains R).obj E) I n) (b : CohomologyClass ((chains R).obj E) J m)
    (ha : cpull ((chains R).map f) I n a = 0) (hb : cpull ((chains R).map g) J m b = 0) : μ.cup E hk a b = 0 := by sorry
