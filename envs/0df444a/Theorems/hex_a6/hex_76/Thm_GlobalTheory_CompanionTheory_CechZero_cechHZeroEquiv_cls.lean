-- Prove2me | Theorems.hex_a6.hex_76.Thm_GlobalTheory_CompanionTheory_CechZero_cechHZeroEquiv_cls
-- name    : GlobalTheory.CompanionTheory.CechZero.cechHZeroEquiv_cls
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:52:17.281629+00:00
-- url     : https://prove2.me/theorems/a676527e-cf16-5d19-ad57-ffdb09f0089a
-- title:
--   Cech Zero: cech HZero Equiv cls
-- statement:
--   The Cech Zero construction uses the cech HZero Equiv cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechH0PullCompat.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechH0PullCompat.lean#L8-L15

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_64.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechH0PullCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechZero

theorem GlobalTheory.CompanionTheory.CechZero.cechHZeroEquiv_cls {X : TopCat.{0}} {ι : Type} (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{0})
    (U : ι → Opens X) (hP : Presheaf.IsSheaf (Opens.grothendieckTopology X) P) (hU : iSup U = ⊤)
    (s : P.obj (op ⊤)) (σ : Cochain P U 0) (h : GroundTheory.Arith.SchemeCoh.d P U 0 σ = 0)
    (hσ : σ = (globalCocycle P U s).1) :
    GroundTheory.Arith.SchemeCoh.cechHZeroEquiv P U hP hU (GroundTheory.Arith.SchemeCoh.cls σ h) = s := by sorry
