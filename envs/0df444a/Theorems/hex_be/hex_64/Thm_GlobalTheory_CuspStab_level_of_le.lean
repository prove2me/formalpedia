-- Prove2me | Theorems.hex_be.hex_64.Thm_GlobalTheory_CuspStab_level_of_le
-- name    : GlobalTheory.CuspStab.level_of_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T04:52:26.083493+00:00
-- url     : https://prove2.me/theorems/be64bc79-2595-539d-a698-20381801b333
-- title:
--   Cusp Stab: level of le
-- statement:
--   The Cusp Stab construction uses the level of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCompactSupportSum.lean#L215-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCompactSupportSum.lean#L215-L217

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_69.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteCompactRepStatement
import Definitions.hex_83.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemZalgCommuteLieActionStatement
import Definitions.hex_7e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCompactOrbitLieDerivativeStatement
import Definitions.hex_9d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormDerivativeModerateGrowth
import Definitions.hex_6d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspFormStatement
import Definitions.hex_c5.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchLieDerivativeExists
import Definitions.hex_b0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.CuspStab
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CuspStab.level_of_le {φ ψ : Sm E a} (h : IsOpen {k | finRep E a k φ = φ})
    (hle : ∀ k, finRep E a k φ = φ → finRep E a k ψ = ψ) : IsOpen {k | finRep E a k ψ = ψ} := by sorry
