-- Prove2me | Theorems.hex_6d.hex_0c.Thm_GlobalTheory_CompanionTheory_Jp_AvgRes_avgK_res
-- name    : GlobalTheory.CompanionTheory.Jp.AvgRes.avgK_res
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:04:03.911381+00:00
-- url     : https://prove2.me/theorems/6d0cd7e2-b57e-5030-a0a8-9ad6b8a3737f
-- title:
--   Avg Res: avg K res
-- statement:
--   The Avg Res construction uses the avg K res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AverageOverMaximalCompactResidue.lean#L90-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AverageOverMaximalCompactResidue.lean#L90-L98

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_22.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundednessStatement
import Definitions.hex_e6.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageOverMaximalCompactResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.AvgRes
variable {O : Type} [CommRing O] [IsLocalRing O]

theorem GlobalTheory.CompanionTheory.Jp.AvgRes.avgK_res : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Fintype (IsLocalRing.ResidueField O)]
    (n : ℕ) (ϖ : O), Irreducible ϖ → ∀ f : GL (Ix n) (IsLocalRing.ResidueField O) → ℂ,
      avgK ϖ (fun κ => f (resK κ)) = sumG f / (Nat.card (GL (Ix n) (IsLocalRing.ResidueField O)) : ℂ) := by sorry
