-- Prove2me | Theorems.hex_b5.hex_c0.Thm_P2M_Formalism_L2_Ker_frame_mem_lattice_iff_std__7062a068c74d
-- name    : P2M_Formalism_L2_Ker_frame_mem_lattice_iff_std__7062a068c74d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:19:18.633183+00:00
-- url     : https://prove2.me/theorems/b5c0d7f5-674e-57ab-a4e6-655eac36dd71
-- title:
--   P2 M Formalism L2 Ker frame mem lattice iff std  7062a068c74d: P2 M Formalism L2 Ker frame mem lattice iff std  7062a068c74d
-- statement:
--   The P2 M Formalism L2 Ker frame mem lattice iff std  7062a068c74d construction uses the P2 M Formalism L2 Ker frame mem lattice iff std  7062a068c74d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/MemGoodPrimesOfNoExceptional.lean#L335-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/MemGoodPrimesOfNoExceptional.lean#L335-L339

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) {u : Pr.Word}

theorem P2M_Formalism_L2_Ker_frame_mem_lattice_iff_std__7062a068c74d {j : ℕ} (p : ChPt (R := R) sel mu u j) (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs) (v : Sp X.E (R.N j)) :
    frsF sel mu p P v ∈ p.deco.1.at P.1 ↔ v ∈ stdAt X.E (R.N j) P.1 := by sorry

alias «Formalism».«L2».«Ker».«frame_mem_lattice_iff_std'» := P2M_Formalism_L2_Ker_frame_mem_lattice_iff_std__7062a068c74d
