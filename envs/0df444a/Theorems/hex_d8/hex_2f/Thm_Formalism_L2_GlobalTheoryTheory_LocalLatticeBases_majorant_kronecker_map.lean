-- Prove2me | Theorems.hex_d8.hex_2f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_majorant_kronecker_map
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.majorant_kronecker_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:11:08.390903+00:00
-- url     : https://prove2.me/theorems/d82f3862-11b6-5db1-af5a-abd636633ac5
-- title:
--   Local Lattice Bases: majorant kronecker map
-- statement:
--   The Local Lattice Bases construction uses the majorant kronecker map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/SlopeRamifiedInducedPrimeField.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/SlopeRamifiedInducedPrimeField.lean#L17-L33

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Definitions.hex_ba.hex_c2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeRamifiedInducedPrimeField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col NumberField Module
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
  {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Type) [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
  [∀ i, DecidableEq (G i)]

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.majorant_kronecker_map (B Wh : HLat K) {α β : Type} [Fintype α] [Fintype β]
    (Ψ : (α → Wh.V) →ₗ[K] B.V)
    (hmaj : ∀ v F F', majAt B.b B.X v (Ψ F) (Ψ F') = ∑ a, majAt Wh.b Wh.X v (F a) (F' a))
    (t : Matrix β α ℤ) (v : InfinitePlace K) (F F' : β → Wh.V) :
    majAt B.b B.X v ((Ψ ∘ₗ T2.kronMap K Wh.V t) F) ((Ψ ∘ₗ T2.kronMap K Wh.V t) F') =
      ∑ b, ∑ c, (((t * t.transpose) b c : ℤ) : ℂ) * majAt Wh.b Wh.X v (F b) (F' c) := by sorry
