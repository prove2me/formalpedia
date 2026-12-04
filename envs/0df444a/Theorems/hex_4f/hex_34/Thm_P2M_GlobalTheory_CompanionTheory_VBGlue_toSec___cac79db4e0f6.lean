-- Prove2me | Theorems.hex_4f.hex_34.Thm_P2M_GlobalTheory_CompanionTheory_VBGlue_toSec___cac79db4e0f6
-- name    : P2M_GlobalTheory_CompanionTheory_VBGlue_toSec___cac79db4e0f6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:44:27.589231+00:00
-- url     : https://prove2.me/theorems/4f344886-6bc7-58a5-bc35-4310a2db5ac9
-- title:
--   P2 M Global Theory Companion Theory VBGlue to Sec   cac79db4e0f6: P2 M Global Theory Companion Theory VBGlue to Sec   cac79db4e0f6
-- statement:
--   The P2 M Global Theory Companion Theory VBGlue to Sec   cac79db4e0f6 construction uses the P2 M Global Theory Companion Theory VBGlue to Sec   cac79db4e0f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineCoverCohomologyFinite.lean#L257-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineCoverCohomologyFinite.lean#L257-L263

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSheafSecPresheaf
import Definitions.hex_42.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverCohomologyFinite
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.VBGlue
open GroundTheory.Arith.SchemeCoh
universe w
attribute [local instance] VB.fin
variable {X : Scheme.{0}} {O : Type} [CommRing O] {str : ∀ V : X.Opens, O →+* Γ(X, V)} {ι : Type}
  {U : ι → X.Opens} {K : Cos.{w} O} (V : VB str U K)

theorem P2M_GlobalTheory_CompanionTheory_VBGlue_toSec___cac79db4e0f6 (n : ℕ) (b : Fin (n + 2)) (x : K.X n) (i : Fin (n + 2) → ι) :
    toSec V (n + 1) (K.δ n b x) i =
      secRes V.g (capO_comp U i b.succAbove) (toSec V n x (i ∘ b.succAbove)) := by sorry

alias «GlobalTheory».«CompanionTheory».«VBGlue».«toSec_δ» := P2M_GlobalTheory_CompanionTheory_VBGlue_toSec___cac79db4e0f6
