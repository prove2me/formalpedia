-- Prove2me | Theorems.hex_7e.hex_d6.Thm_GlobalTheory_CosetDistinct_lowU_mul_lowU
-- name    : GlobalTheory.CosetDistinct.lowU_mul_lowU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:30:13.692437+00:00
-- url     : https://prove2.me/theorems/7ed6aaff-31d6-5725-9599-dac79d3b5124
-- title:
--   Coset Distinct: low U mul low U
-- statement:
--   The Coset Distinct construction uses the low U mul low U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LowerUnipotentBlockDiagCosetsDistinct.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LowerUnipotentBlockDiagCosetsDistinct.lean#L16-L17

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockDetLowUEmb
import Definitions.hex_61.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerUnipotentBlockDiagCosetsDistinct
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke GlobalTheory.LowerHecke
noncomputable section
open GlobalTheory GlobalTheory.CosetDistinct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
local notation "E" m => emb₂ k (Equiv.refl (A ⊕ D)) (1, m)

theorem GlobalTheory.CosetDistinct.lowU_mul_lowU (a b : Matrix D A k) : (lowU a * lowU b : GL (A ⊕ D) k) = lowU (a + b) := by sorry
