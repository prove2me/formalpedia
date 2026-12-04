-- Prove2me | Theorems.hex_a1.hex_ff.Thm_GlobalTheory_Proof_FockBlockMonotone_blk_brOne_eq
-- name    : GlobalTheory.Proof.FockBlockMonotone.blk_brOne_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:48:09.077318+00:00
-- url     : https://prove2.me/theorems/a1ffdc86-2d1c-57b0-8f2e-a235d783d52b
-- title:
--   Fock Block Monotone: blk br One eq
-- statement:
--   The Fock Block Monotone construction uses the blk br One eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HeightsranchOne.lean#L388-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HeightsranchOne.lean#L388-L398

import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_1b.hex_ac.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_InterlaceDifferenceShiftInvariant
import Definitions.hex_cb.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeightsranchOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.FockBlockMonotone

theorem GlobalTheory.Proof.FockBlockMonotone.blk_brOne_eq : ∀ {ι : Type} [Fintype ι] {N n : ℕ} (hN : N = n + 1) (lam : ι → DomWeight N) (sg : ι → DomWeight n) (p : Pol ℂ ι N), Formalism.MainNotions.product_first_zeroth_parts.blk (fun τ => Formalism.L2.Ker.brOne ℂ hN (lam τ) (sg τ)) p = (Br.brStdP hN lam sg p : Pol ℂ ι n) := by sorry
