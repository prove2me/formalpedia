-- Prove2me | Theorems.hex_a5.hex_d1.Thm_GlobalTheory_T_covolume_eq_selfDual_lattices_same_hermitian_space
-- name    : GlobalTheory.T.covolume_eq_selfDual_lattices_same_hermitian_space
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T03:14:26.480194+00:00
-- url     : https://prove2.me/theorems/a5d1d5b9-b930-5a00-b1b5-37bd240c4340
-- title:
--   T: covolume eq self Dual lattices same hermitian space
-- statement:
--   The T construction uses the covolume eq self Dual lattices same hermitian space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeEqSelfDualLatticesSameHermitianSpaceStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeEqSelfDualLatticesSameHermitianSpaceStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeEqSelfDualLatticesSameHermitianSpace
import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_e7.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeEqSelfDualLatticesSameHermitianSpaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.covolume_eq_selfDual_lattices_same_hermitian_space : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (r : ℕ) (Y Y' : ReciprocityTheory.ChartRestriction.G.FD.Data E r), (∀ p : ℕ, p.Prime → l.GoodAt p) → (∀ τ : E →+* ℂ, τ ∈ Y.Ψ ↔ τ (H.rt : E) = H.rt0) → Y'.Ψ = Y.Ψ → Y'.Gm = Y.Gm → Y'.ξ0 = Y.ξ0 → Y'.p0 = Y.p0 → 1 ≤ Y.p0 → Y.p0 < r → GlobalTheory.EqCovol.IsLevGrp l Y → GlobalTheory.EqCovol.IsLevGrp l Y' → GlobalTheory.EqCovol.IsSelfDualTr Y → GlobalTheory.EqCovol.IsSelfDualTr Y' → GlobalTheory.TrueCx.covol Y = GlobalTheory.TrueCx.covol Y' := by sorry
