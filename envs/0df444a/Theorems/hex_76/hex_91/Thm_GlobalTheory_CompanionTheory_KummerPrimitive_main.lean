-- Prove2me | Theorems.hex_76.hex_91.Thm_GlobalTheory_CompanionTheory_KummerPrimitive_main
-- name    : GlobalTheory.CompanionTheory.KummerPrimitive.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:27:19.184515+00:00
-- url     : https://prove2.me/theorems/76913376-912c-592b-a290-ba840562b81c
-- title:
--   Kummer Primitive: main
-- statement:
--   The Kummer Primitive construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechTripleSubfaceZero.lean#L117-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechTripleSubfaceZero.lean#L117-L175

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_86.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechTripleSubfaceZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KummerPrimitive

theorem GlobalTheory.CompanionTheory.KummerPrimitive.main : CrystallineSemistableComparison.E.EvExt → CrystallineSemistableComparison.E.EvNat → CrystallineSemistableComparison.E.EvDel → CrystallineSemistableComparison.E.RepConc → CrystallineSemistableComparison.E.RepBasic → CrystallineSemistableComparison.E.CechPt →
    CrystallineSemistableComparison.E.FirstChernCoboundary := by sorry
