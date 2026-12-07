-- Prove2me | Theorems.hex_b8.hex_3c.Thm_PositivityTheory_RgUd_CellE_geom_bound
-- name    : PositivityTheory.RgUd.CellE.geom_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:03:04.679729+00:00
-- url     : https://prove2.me/theorems/b83cfef4-d65b-5f8d-be07-75a2c28ee5c5
-- title:
--   Cell E: geom bound
-- statement:
--   The Cell E construction uses the geom bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/PiTensorNontriviality/ExpLow.lean#L100-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/OpenCellDecomposition/PiTensorNontriviality/ExpLow.lean#L100-L123

import Definitions.hex_a0.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_IsInvForm
import Definitions.hex_e6.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerHeredityStatement
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_4b.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_PiTensorNontriviality_ExpLow
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GroundTheory.Automorphic.Whittaker
open scoped TensorProduct
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellE
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.CellE.geom_bound (b s : ℝ) (m : ℕ) (hm : 1 ≤ m) (hb0 : 0 < b) (hb1 : b < 1) (g : ℕ → ℝ) (hg : Summable g) (q : ℝ)
    (hq : 0 < q) (i₀ : ℕ) (hterm : ∀ i ≥ i₀, g i = (b ^ m * (b ^ ((m : ℝ) * s)) ^ 2) ^ i * q) : -1 / 2 < s := by sorry
