-- Prove2me | Theorems.hex_a1.hex_bd.Thm_GlobalTheory_CompanionTheory_GE_TwGen_genHom_add
-- name    : GlobalTheory.CompanionTheory.GE.TwGen.genHom_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:56:51.217337+00:00
-- url     : https://prove2.me/theorems/a1bdb6db-4d1f-501a-8fa1-131032402a33
-- title:
--   Tw Gen: gen Hom add
-- statement:
--   The Tw Gen construction uses the gen Hom add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneratedSubsheafAddLeSup.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneratedSubsheafAddLeSup.lean#L29-L37

import Mathlib
import Definitions.hex_48.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenHom
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafAddLeSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.TwGen
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.TwGen

theorem GlobalTheory.CompanionTheory.GE.TwGen.genHom_add {X : Scheme.{0}} {H : ReciprocityTheory.ChartRestriction.G.Semi.LB X} (hH : H.IsLB) {P : X.Modules}
    (n : ℤ) (b c : Γ(GlobalTheory.twistZ P H n, ⊤)) :
    genHom hH n (b + c) = genHom hH n b + genHom hH n c := by sorry
