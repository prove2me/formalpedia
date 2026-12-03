-- Prove2me | Theorems.hex_4c.hex_7c.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WMan_Opn_isBlockMap_v__cb464f4c0679
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_PB_WMan_Opn_isBlockMap_v__cb464f4c0679
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:09:58.037241+00:00
-- url     : https://prove2.me/theorems/4c7c69d9-8ce9-551d-8bcb-d92fc940f045
-- title:
--   P2 M Global Theory Companion Theory Ar PB WMan Opn is Block Map v  cb464f4c0679: P2 M Global Theory Companion Theory Ar PB WMan Opn is Block Map v  cb464f4c0679
-- statement:
--   The P2 M Global Theory Companion Theory Ar PB WMan Opn is Block Map v  cb464f4c0679 construction uses the P2 M Global Theory Companion Theory Ar PB WMan Opn is Block Map v  cb464f4c0679 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartSixth.lean#L55-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartSixth.lean#L55-L63

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_e9.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentSwapVarietiesArithmeticStatement
import Definitions.hex_f9.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSecond
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_60.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSixth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Opn
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_PB_WMan_Opn_isBlockMap_v__cb464f4c0679 (k₀ : K) : IsBlockMap (some : K → Option K) (v₀ (ι := ι) k₀) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«PB».«WMan».«Opn».«isBlockMap_v₀» := P2M_GlobalTheory_CompanionTheory_Ar_PB_WMan_Opn_isBlockMap_v__cb464f4c0679
