-- Prove2me | Theorems.hex_cb.hex_e7.Thm_Formalism_L2_Ker_ftY_move2
-- name    : Formalism.L2.Ker.ftY_move2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:26:20.53151+00:00
-- url     : https://prove2.me/theorems/cbe7a04e-03c7-54e0-a638-1cda6de13e85
-- title:
--   Ker: ft Y move2
-- statement:
--   The Ker construction uses the ft Y move2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/MemGoodPrimesOfNoExceptional.lean#L110-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/MemGoodPrimesOfNoExceptional.lean#L110-L164

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_42.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivStmt
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))

theorem Formalism.L2.Ker.ftY_move2 (hcst : cst.Ok) (w : rowSG Pr sel mu) (hw : w.1 ∈ Pr.vGs) {n : ℕ} (κ : ↥(GLint X.E n w.1))
    (η : Sp X.E n →ₗ[X.E] X.E) (y y₁ : Sp X.E n) (hδ : κ.1 y₁ - y ∈ stdAt X.E n w.1)
    (hq : ((qOf w.1 : ℕ) : X.E) • y ∈ stdAt X.E n w.1) :
    ftY sel mu cst w (η ∘ₗ κ.1.toLinearMap) y₁ = ftY sel mu cst w η y := by sorry
