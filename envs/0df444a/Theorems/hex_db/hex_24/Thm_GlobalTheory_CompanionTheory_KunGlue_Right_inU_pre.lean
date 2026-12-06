-- Prove2me | Theorems.hex_db.hex_24.Thm_GlobalTheory_CompanionTheory_KunGlue_Right_inU_pre
-- name    : GlobalTheory.CompanionTheory.KunGlue.Right.inU_pre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:38:25.993241+00:00
-- url     : https://prove2.me/theorems/db24f850-b03a-590f-ad53-d53f386bdb30
-- title:
--   Right: in U pre
-- statement:
--   The Right construction uses the in U pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KuennethProductLocalGlobal.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KuennethProductLocalGlobal.lean#L17-L20

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeXD
import Definitions.hex_19.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethProductLocalCoordsStatement
import Definitions.hex_c1.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethMayerVietorisLeftStatement
import Definitions.hex_34.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethOfRestrictBijectiveStatement
import Definitions.hex_40.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethProductLocalGlobal
import Theorems.hex_68.hex_15.Thm_P2M_UpperTheory_Reformulated_B_Qn17_tensor_sub_right__20d7dad48d50

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct DirectSum GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.KunGlue
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunGlue GlobalTheory.CompanionTheory.KunGlue.Right
variable {K : Type} [Field K]

theorem GlobalTheory.CompanionTheory.KunGlue.Right.inU_pre (hs : SiteLaws) {Z Y : Scheme.{0}} {p : Z ⟶ Spec (CommRingCat.of K)} {r : Y ⟶ Spec (CommRingCat.of K)}
    (u : Y ⟶ Z) (hu : u ≫ p = r) (V : Z.Opens) (T) : inU r (u ⁻¹ᵁ V) T ↔ inU p V ((smS u hu).G.obj T) := by sorry
