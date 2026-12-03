-- Prove2me | Theorems.hex_87.hex_19.Thm_GlobalTheory_K5_GeoKummer_kaehler_map_ex
-- name    : GlobalTheory.K5.GeoKummer.kaehler_map_ex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T07:01:52.349701+00:00
-- url     : https://prove2.me/theorems/87190105-23aa-5c9f-a48a-ab9a1bd96df6
-- title:
--   Geo Kummer: kaehler map ex
-- statement:
--   The Geo Kummer construction uses the kaehler map ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCocycleValueExpansionEqLogDerivSmul.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCocycleValueExpansionEqLogDerivSmul.lean#L14-L23

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerDRootTwist
import Definitions.hex_be.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionKaehlerSpanDlogIndepStatement
import Definitions.hex_3b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmulKaehlerDReparametrizationEqStatement
import Definitions.hex_04.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleValueExpansionEqLogDerivSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.GeoKummer
open Polynomial

theorem GlobalTheory.K5.GeoKummer.kaehler_map_ex (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (f : A →ₐ[R] B) :
    ∃ φ : KaehlerDifferential R A →+ KaehlerDifferential R B, ∀ a x : A,
      φ (a • KaehlerDifferential.D R A x) = f a • KaehlerDifferential.D R B (f x) := by sorry
