-- Prove2me | Theorems.hex_ae.hex_fb.Thm_GlobalTheory_BaseVacuum_matrix_eq_sum_putB
-- name    : GlobalTheory.BaseVacuum.matrix_eq_sum_putB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:59:40.426586+00:00
-- url     : https://prove2.me/theorems/aefb76c3-2e3b-58eb-9e47-6df201a68f5f
-- title:
--   Base Vacuum: matrix eq sum put B
-- statement:
--   The Base Vacuum construction uses the matrix eq sum put B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthonormalBasisBlockVacuumLatticeBasisFamily.lean#L101-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrthonormalBasisBlockVacuumLatticeBasisFamily.lean#L101-L119

import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_e6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthonormalBasisBlockVacuumLatticeBasisFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.BaseVacuum
open Classical
noncomputable section
open GlobalTheory GlobalTheory.BaseVacuum
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem GlobalTheory.BaseVacuum.matrix_eq_sum_putB (B : Base D cc δ) (n n' : ℕ) (M : Matrix (Fin (n' * 2)) (Fin (n * 2)) D.host.E) :
    M = ∑ k : Fin n' × Fin n, ∑ w : Fin 4 × D.what₂.Tau,
      B.γ₀.g (fun a => M (posE n n' (k, a)).1 (posE n n' (k, a)).2) w • putB D k (xv B w) := by sorry
