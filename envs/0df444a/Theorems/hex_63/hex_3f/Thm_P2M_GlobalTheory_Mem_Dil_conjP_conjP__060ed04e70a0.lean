-- Prove2me | Theorems.hex_63.hex_3f.Thm_P2M_GlobalTheory_Mem_Dil_conjP_conjP__060ed04e70a0
-- name    : P2M_GlobalTheory_Mem_Dil_conjP_conjP__060ed04e70a0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:59:19.556773+00:00
-- url     : https://prove2.me/theorems/633ff169-07f4-5784-ad11-443e6e722876
-- title:
--   P2 M Global Theory Mem Dil conj P conj P  060ed04e70a0: P2 M Global Theory Mem Dil conj P conj P  060ed04e70a0
-- statement:
--   The P2 M Global Theory Mem Dil conj P conj P  060ed04e70a0 construction uses the P2 M Global Theory Mem Dil conj P conj P  060ed04e70a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiamondElementIntegralSupportLastRow.lean#L363-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiamondElementIntegralSupportLastRow.lean#L363-L364

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Theorems.hex_b1.hex_e0.Thm_P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651
import Theorems.hex_ac.hex_08.Thm_P2M_GlobalTheory_CharVal_conjP_conjP__30e8d6e9d4f6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Dil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {hc : Formalism.BasicNotions.CMData F E} {n T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {S : Formalism.L2.Forms.StepLevel F E hc.sig (1 : Matrix (Fin n) (Fin n) E) T f bad}
  {π : 𝓞 E} {P : HeightOneSpectrum (𝓞 E)} {v : HeightOneSpectrum (𝓞 F)}
local notation "ι" => Formalism.UG.inclE (F := F) (v.adicCompletion F)

theorem P2M_GlobalTheory_Mem_Dil_conjP_conjP__060ed04e70a0 (P : HeightOneSpectrum (𝓞 E)) : conjPrime₂ (conjPrime₂ P) = P := by sorry

alias «GlobalTheory».«Mem».«Dil».«conjP_conjP'» := P2M_GlobalTheory_Mem_Dil_conjP_conjP__060ed04e70a0
