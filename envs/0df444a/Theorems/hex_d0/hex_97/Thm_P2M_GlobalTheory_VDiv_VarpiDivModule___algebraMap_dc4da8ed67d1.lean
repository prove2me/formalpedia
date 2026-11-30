-- Prove2me | Theorems.hex_d0.hex_97.Thm_P2M_GlobalTheory_VDiv_VarpiDivModule___algebraMap_dc4da8ed67d1
-- name    : P2M_GlobalTheory_VDiv_VarpiDivModule___algebraMap_dc4da8ed67d1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:07:00.614171+00:00
-- url     : https://prove2.me/theorems/d097e81f-c8a9-4d24-8e0f-8dbaf32225fd
-- title:
--   P2 M Global Theory VDiv Varpi Div Module   algebra Map dc4da8ed67d1: P2 M Global Theory VDiv Varpi Div Module   algebra Map dc4da8ed67d1
-- statement:
--   The P2 M Global Theory VDiv Varpi Div Module   algebra Map dc4da8ed67d1 construction uses the P2 M Global Theory VDiv Varpi Div Module   algebra Map dc4da8ed67d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DieuUnifDiagNotSurjective.lean#L32-L34

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_6e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DieuUnifDiagNotSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Module Matrix
open GlobalTheory GlobalTheory.VDiv
variable (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] (S : Type) [CommRing S] [Algebra O S]
open GlobalTheory.VDiv.VarpiDivModule
variable {p O S}

theorem P2M_GlobalTheory_VDiv_VarpiDivModule___algebraMap_dc4da8ed67d1 [Algebra ℤ_[p] O] (H : VarpiDivModule p O S) (a : ℤ_[p]) :
    H.ι (algebraMap ℤ_[p] O a) = algebraMap ℤ_[p] (End H.G) a := by sorry

alias «GlobalTheory».«VDiv».«VarpiDivModule».«ι_algebraMap» := P2M_GlobalTheory_VDiv_VarpiDivModule___algebraMap_dc4da8ed67d1
