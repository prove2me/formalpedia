-- Prove2me | Theorems.hex_7f.hex_b7.Thm_GlobalTheory_Proof_latticeSandwich_of_latticeNormalForm_smul_int_of_mem_nfLat
-- name    : GlobalTheory.Proof.latticeSandwich_of_latticeNormalForm.smul_int_of_mem_nfLat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:22:28.662661+00:00
-- url     : https://prove2.me/theorems/7fb7ca9d-9a1e-5531-b01f-84cf487aa54c
-- title:
--   lattice Sandwich of lattice Normal Form: smul int of mem nf Lat
-- statement:
--   The lattice Sandwich of lattice Normal Form construction uses the smul int of mem nf Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeSandwichOfLatticeNormalForm.lean#L103-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeSandwichOfLatticeNormalForm.lean#L103-L122

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_7d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeSandwichOfLatticeNormalForm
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
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.latticeSandwich_of_latticeNormalForm
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.Proof.latticeSandwich_of_latticeNormalForm.smul_int_of_mem_nfLat {P : HeightOneSpectrum (𝓞 E)} {n c j : ℕ} {e : Fin c → ℤ} (he : ∀ i, -(j : ℤ) ≤ e i)
    {z : Sp E n} (hz : IntV P z) {x : Sp E (n + c)} (hx : x ∈ nfLat P n c e z) : IntV P (((qOf P : E) ^ j) • x) := by sorry
