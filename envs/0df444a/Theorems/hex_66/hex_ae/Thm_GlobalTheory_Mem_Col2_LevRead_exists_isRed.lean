-- Prove2me | Theorems.hex_66.hex_ae.Thm_GlobalTheory_Mem_Col2_LevRead_exists_isRed
-- name    : GlobalTheory.Mem.Col2.LevRead.exists_isRed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:08:08.114892+00:00
-- url     : https://prove2.me/theorems/66ae401a-9d27-5867-8f3f-800ed3ba26b7
-- title:
--   Lev Read: exists is Red
-- statement:
--   The Lev Read construction uses the exists is Red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueEqZeroIff.lean#L347-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueEqZeroIff.lean#L347-L358

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevRead
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
variable {F : Type} [Field F] [NumberField F] [Algebra F E] {n : ℕ}

theorem GlobalTheory.Mem.Col2.LevRead.exists_isRed {x : GL (Fin n) (AfE F E)}
    (h : ∀ i j, Valued.v (adAt F P ((x : Matrix (Fin n) (Fin n) (AfE F E)) i j)) ≤ 1)
    (h' : ∀ i j, Valued.v (adAt F P (((x⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) i j)) ≤ 1) :
    ∃ A : GL (Fin n) (𝓞 E ⧸ P.asIdeal), IsRed P x A := by sorry
