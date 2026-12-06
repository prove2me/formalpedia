-- Prove2me | Theorems.hex_af.hex_17.Thm_P2M_GlobalTheory_CompanionTheory_VBAff_cochainEquiv___fb43ea21cdbd
-- name    : P2M_GlobalTheory_CompanionTheory_VBAff_cochainEquiv___fb43ea21cdbd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:56:22.734695+00:00
-- url     : https://prove2.me/theorems/af174247-432c-52a3-8741-a5cbaf39335e
-- title:
--   P2 M Global Theory Companion Theory VBAff cochain Equiv   fb43ea21cdbd: P2 M Global Theory Companion Theory VBAff cochain Equiv   fb43ea21cdbd
-- statement:
--   The P2 M Global Theory Companion Theory VBAff cochain Equiv   fb43ea21cdbd construction uses the P2 M Global Theory Companion Theory VBAff cochain Equiv   fb43ea21cdbd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineCoverHigherCohomologyVanishes.lean#L406-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineCoverHigherCohomologyVanishes.lean#L406-L417

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_92.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_AffineVanishing
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_e7.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverHigherCohomologyVanishes
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.VBAff
open GroundTheory.Arith.SchemeCoh
attribute [local instance] VB.fin
variable {O : Type} [CommRing O] {X : Scheme.{0}} {str : ∀ W : X.Opens, O →+* Γ(X, W)}
  {ι : Type} {U : ι → X.Opens} {K : Cos.{1} O} (V : VB str U K)

theorem P2M_GlobalTheory_CompanionTheory_VBAff_cochainEquiv___fb43ea21cdbd (n : ℕ) (j : Fin (n + 2)) (x : K.X n) (i : Fin (n + 2) → ι) :
    cochainEquiv V (n + 1) (K.δ n j x) i =
      res (modulesAb (toMod U V.κ V.g)).obj (inter_le_comp U i j.succAbove)
        (cochainEquiv V n x (i ∘ j.succAbove)) := by sorry

alias «GlobalTheory».«CompanionTheory».«VBAff».«cochainEquiv_δ» := P2M_GlobalTheory_CompanionTheory_VBAff_cochainEquiv___fb43ea21cdbd
