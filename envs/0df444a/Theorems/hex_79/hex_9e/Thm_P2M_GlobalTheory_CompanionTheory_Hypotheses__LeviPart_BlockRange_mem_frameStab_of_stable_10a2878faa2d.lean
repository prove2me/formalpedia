-- Prove2me | Theorems.hex_79.hex_9e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_mem_frameStab_of_stable_10a2878faa2d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_mem_frameStab_of_stable_10a2878faa2d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:00:56.563348+00:00
-- url     : https://prove2.me/theorems/799e011f-5179-52a2-ab4d-cb9367cba47c
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range mem frame Stab of stable 10a2878faa2d: P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range mem frame Stab of sta
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range mem frame Stab of stable 10a2878faa2d construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range mem frame Stab of stable 10a2878faa2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryAdelicUnipotentLift.lean#L88-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryAdelicUnipotentLift.lean#L88-L123

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Definitions.hex_26.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbNormalises
import Definitions.hex_e6.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryAdelicUnipotentLift
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_mem_frameStab_of_stable_10a2878faa2d {Z : Matrix (Fin n) (Fin r) E} {k : Fin r} {L : Matrix (Fin (k.val + 1)) (Fin n) E}
    (hL : L * initCols Z k = 1) {g : GAd σ J}
    (h1 : ∀ y ∈ colSpan F Z {i | i ≤ k}, (GlobalTheory.AdelicU.matHom (AF F) σ J g).1 *ᵥ y ∈ colSpan F Z {i | i ≤ k})
    (h2 : ∀ y ∈ colSpan F Z {i | i ≤ k}, (GlobalTheory.AdelicU.matHom (AF F) σ J g⁻¹).1 *ᵥ y ∈ colSpan F Z {i | i ≤ k}) :
    g ∈ frameStab σ J (initCols Z k) ⊤ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«BlockRange».«mem_frameStab_of_stable» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_mem_frameStab_of_stable_10a2878faa2d
