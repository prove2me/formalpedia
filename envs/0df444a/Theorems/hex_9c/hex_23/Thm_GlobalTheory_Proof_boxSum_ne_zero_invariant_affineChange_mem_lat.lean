-- Prove2me | Theorems.hex_9c.hex_23.Thm_GlobalTheory_Proof_boxSum_ne_zero_invariant_affineChange_mem_lat
-- name    : GlobalTheory.Proof.boxSum_ne_zero_invariant_affineChange.mem_lat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:47:40.40452+00:00
-- url     : https://prove2.me/theorems/9c23b765-d229-5f88-8788-7a14aa771ebd
-- title:
--   box Sum ne zero invariant affine Change: mem lat
-- statement:
--   The box Sum ne zero invariant affine Change construction uses the mem lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/BoxSumNeZeroInvariantAffineChange.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/BoxSumNeZeroInvariantAffineChange.lean#L39-L40

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_2b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BoxSumNeZeroInvariantAffineChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.QNormal
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.boxSum_ne_zero_invariant_affineChange
open GlobalTheory.Proof.NormalFormAtPrime
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.Proof.boxSum_ne_zero_invariant_affineChange.mem_lat {P : HeightOneSpectrum (𝓞 E)} {ι : Type} {c : E} {u : ι → E} :
    u ∈ lat P ι c ↔ ∀ i, IntAt P (c * u i) := by sorry
