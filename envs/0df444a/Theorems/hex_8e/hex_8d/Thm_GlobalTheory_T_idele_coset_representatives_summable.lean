-- Prove2me | Theorems.hex_8e.hex_8d.Thm_GlobalTheory_T_idele_coset_representatives_summable
-- name    : GlobalTheory.T.idele_coset_representatives_summable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:06:57.419338+00:00
-- url     : https://prove2.me/theorems/8e8d0607-9a29-5de0-a2dd-e727227af8ee
-- title:
--   T: idele coset representatives summable
-- statement:
--   The T construction uses the idele coset representatives summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleCosetRepresentativesSummableStatement.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleCosetRepresentativesSummableStatement.lean#L14-L19

import Mathlib
import Definitions.hex_ac.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCosetRepresentativesSummable
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_95.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCosetRepresentativesSummableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.idele_coset_representatives_summable : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (s m : ℕ), 2 ≤ s → 0 < m →
    ∃ b : ℕ → (AE F E)ˣ, (∀ j w, GlobalTheory.Doubling.unitInf F E w (b j) = 1) ∧
      (∀ l : (AE F E)ˣ, (∀ i v, evFin F v ((m : AF F) * GlobalTheory.IdeleDecay.coord F E l.1 i) ∈ v.adicCompletionIntegers F) →
        ∃ j, (b j)⁻¹ * l ∈ GlobalTheory.IdeleTate.stab F E) ∧
      Summable (fun j => (GlobalTheory.IdeleTate.absFin F E (b j) : ℝ) ^ s) := by sorry
