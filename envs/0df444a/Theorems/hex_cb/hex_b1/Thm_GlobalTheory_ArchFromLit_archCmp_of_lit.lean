-- Prove2me | Theorems.hex_cb.hex_b1.Thm_GlobalTheory_ArchFromLit_archCmp_of_lit
-- name    : GlobalTheory.ArchFromLit.archCmp_of_lit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T09:52:01.297082+00:00
-- url     : https://prove2.me/theorems/cbb19baa-f12f-50a4-8e05-d6921f01c285
-- title:
--   Arch From Lit: arch Cmp of lit
-- statement:
--   The Arch From Lit construction uses the arch Cmp of lit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ArchimedeanCompatOfLiterature.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ArchimedeanCompatOfLiterature.lean#L12-L17

import Mathlib
import Definitions.hex_91.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Brauer
import Definitions.hex_cb.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HypothesesX
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf
import Definitions.hex_a0.hex_40.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_PhtCmp
import Definitions.hex_15.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnTwistedArgsFirst
import Definitions.hex_fe.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnTwistedArgsSecond
import Definitions.hex_74.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArchimedeanCompatOfLiterature
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.Mem.LiteralAutomorphy
open GlobalTheory GlobalTheory.ArchFromLit

theorem GlobalTheory.ArchFromLit.archCmp_of_lit : LitLoc → LitAut → ∀ hL : GlobalTheory.Published.LocalLanglandsGL, ArchCmp hL := by sorry
