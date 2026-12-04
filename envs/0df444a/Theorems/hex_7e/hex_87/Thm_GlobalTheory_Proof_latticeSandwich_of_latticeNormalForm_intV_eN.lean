-- Prove2me | Theorems.hex_7e.hex_87.Thm_GlobalTheory_Proof_latticeSandwich_of_latticeNormalForm_intV_eN
-- name    : GlobalTheory.Proof.latticeSandwich_of_latticeNormalForm.intV_eN
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:55:29.135729+00:00
-- url     : https://prove2.me/theorems/7e875e57-ab81-56a9-8253-5a1d07c14c5f
-- title:
--   lattice Sandwich of lattice Normal Form: int V e N
-- statement:
--   The lattice Sandwich of lattice Normal Form construction uses the int V e N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeSandwichOfLatticeNormalForm.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeSandwichOfLatticeNormalForm.lean#L33-L38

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

theorem GlobalTheory.Proof.latticeSandwich_of_latticeNormalForm.intV_eN (P : HeightOneSpectrum (𝓞 E)) (N i : ℕ) : IntV P (Loc.eN E N i) := by sorry
