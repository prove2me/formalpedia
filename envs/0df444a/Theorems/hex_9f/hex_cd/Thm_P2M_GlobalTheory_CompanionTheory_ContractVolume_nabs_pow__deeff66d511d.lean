-- Prove2me | Theorems.hex_9f.hex_cd.Thm_P2M_GlobalTheory_CompanionTheory_ContractVolume_nabs_pow__deeff66d511d
-- name    : P2M_GlobalTheory_CompanionTheory_ContractVolume_nabs_pow__deeff66d511d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:44:46.396792+00:00
-- url     : https://prove2.me/theorems/9fcd07b3-545e-5321-985d-9519bcb50d1b
-- title:
--   P2 M Global Theory Companion Theory Contract Volume nabs pow  deeff66d511d: P2 M Global Theory Companion Theory Contract Volume nabs pow  deeff66d511d
-- statement:
--   The P2 M Global Theory Companion Theory Contract Volume nabs pow  deeff66d511d construction uses the P2 M Global Theory Companion Theory Contract Volume nabs pow  deeff66d511d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractingDoubleCosetVolumeBound.lean#L169-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractingDoubleCosetVolumeBound.lean#L169-L170

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_b4.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureImageDoubleCoset
import Definitions.hex_07.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasureImagePrincipalPosLtTop
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockIndexMonotone
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_cb.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingDoubleCosetVolumeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContractVolume
open ValuativeRel Matrix MeasureTheory GroundTheory.Automorphic.GLnLocal
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_ContractVolume_nabs_pow__deeff66d511d (t : kˣ) (n : ℕ) : nabs k (t ^ n) = nabs k t ^ n := by sorry

alias «GlobalTheory».«CompanionTheory».«ContractVolume».«nabs_pow'» := P2M_GlobalTheory_CompanionTheory_ContractVolume_nabs_pow__deeff66d511d
