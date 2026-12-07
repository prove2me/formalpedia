-- Prove2me | Theorems.hex_7d.hex_17.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_fix_of_perp_0bd920ffb326
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_fix_of_perp_0bd920ffb326
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:20:31.35386+00:00
-- url     : https://prove2.me/theorems/7d175568-9c6a-580d-8da2-dc985750b191
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm fix of perp 0bd920ffb326: P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm fix of perp 0bd920ffb326
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm fix of perp 0bd920ffb326 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm fix of perp 0bd920ffb326 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L155-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L155-L165

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_fix_of_perp_0bd920ffb326 {B : Set (Fin r)} {g : GAd σ J} (hg : g ∈ ptStab σ J (colPerp σ J X B ⊓ colPerp σ J Y B))
    (M : Matrix (Fin n) (Fin n) E) (hX : _root_.GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm.blockDiag (E := E) B * (Formalism.UG.cT (σ : E →+* E) X * J * M) = 0)
    (hY : _root_.GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm.blockDiag (E := E) B * (Formalism.UG.cT (σ : E →+* E) Y * J * M) = 0) :
    (GlobalTheory.AdelicU.matHom (AF F) σ J g).1 * M.map (inclR (F := F) (AF F)) = M.map (inclR (F := F) (AF F)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«Comm».«fix_of_perp» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_fix_of_perp_0bd920ffb326
