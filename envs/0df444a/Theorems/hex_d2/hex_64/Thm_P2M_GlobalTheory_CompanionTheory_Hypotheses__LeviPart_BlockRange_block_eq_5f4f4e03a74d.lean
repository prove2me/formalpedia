-- Prove2me | Theorems.hex_d2.hex_64.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_block_eq_5f4f4e03a74d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_block_eq_5f4f4e03a74d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:02:05.182253+00:00
-- url     : https://prove2.me/theorems/d264733b-ef02-5665-849b-a734036cc2bd
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range block eq 5f4f4e03a74d: P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range block eq 5f4f4e03a74d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range block eq 5f4f4e03a74d construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range block eq 5f4f4e03a74d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryAdelicUnipotentLift.lean#L132-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryAdelicUnipotentLift.lean#L132-L151

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Definitions.hex_26.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbNormalises
import Definitions.hex_e6.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryAdelicUnipotentLift
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.BlockRange
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
variable {X Y : Matrix (Fin n) (Fin r) E} {l d : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_block_eq_5f4f4e03a74d {T : Finset (Fin r)} {k : Fin r} (h : l + d ≤ r) (hk : k.val + 1 = l + d) (hd : 1 ≤ d)
    (hT : ∀ j : Fin r, l ≤ j.val → j.val + 1 < l + d → j ∉ T) (hl : l = 0 ∨ ∃ p ∈ T, p.val + 1 = l) :
    block T k = Set.range (bIdx h) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«BlockRange».«block_eq» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_block_eq_5f4f4e03a74d
