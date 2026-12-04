-- Prove2me | Theorems.hex_8f.hex_81.Thm_GlobalTheory_Mem_Col2_PtExist_int_of_uni
-- name    : GlobalTheory.Mem.Col2.PtExist.int_of_uni
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:31:01.59637+00:00
-- url     : https://prove2.me/theorems/8f81aa56-37fc-53c2-a896-f9511dca0705
-- title:
--   Pt Exist: int of uni
-- statement:
--   The Pt Exist construction uses the int of uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedLtOfMem.lean#L139-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedLtOfMem.lean#L139-L150

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_6b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDual
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.PtExist
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "ι" => Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)
variable [StarRing E] (hc : CMData F E)
local notation "σ" => Formalism.UG.sigR (CMData.sig hc) (FiniteAdeleRing (𝓞 F) F)
variable (Q : Finset (HeightOneSpectrum (𝓞 E)))
variable {hc Q} {n : ℕ}

theorem GlobalTheory.Mem.Col2.PtExist.int_of_uni (hQ : ∀ P ∈ Q, conjPrime₂ P ∉ Q) {k : GL (Fin n) (AfE F E)} (hk : k ∈ UAd hc n)
    (h1 : ∀ w, conjPrime₂ w ∉ Q → ∀ i j, Valued.v (adAt F w ((k : Matrix (Fin n) (Fin n) (AfE F E)) i j)) ≤ 1)
    (h2 : ∀ w, conjPrime₂ w ∉ Q → ∀ i j,
      Valued.v (adAt F w (((k⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) i j)) ≤ 1) (i j : Fin n) :
    (k : Matrix (Fin n) (Fin n) (AfE F E)) i j ∈ RInt F E := by sorry
