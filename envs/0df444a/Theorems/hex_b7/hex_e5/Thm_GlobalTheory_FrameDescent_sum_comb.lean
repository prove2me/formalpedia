-- Prove2me | Theorems.hex_b7.hex_e5.Thm_GlobalTheory_FrameDescent_sum_comb
-- name    : GlobalTheory.FrameDescent.sum_comb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T04:52:41.716763+00:00
-- url     : https://prove2.me/theorems/b7e5547b-0b04-565f-8823-5f5fc9686c8d
-- title:
--   Frame Descent: sum comb
-- statement:
--   The Frame Descent construction uses the sum comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameDescendsSubfield.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FrameDescendsSubfield.lean#L22-L25

import Mathlib
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsNatDiagIffIsDiag
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameBaseChangeRingHom
import Definitions.hex_5a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EchelonLowerTriangularOfIsUnitStatement
import Definitions.hex_6e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameDescendsSubfield
import Theorems.hex_61.hex_dc.Thm_GlobalTheory_FlagMod_initSpan_le_of_tri
import Theorems.hex_93.hex_7e.Thm_GlobalTheory_KeyBasis_sum_comb
import Theorems.hex_1c.hex_3c.Thm_GlobalTheory_UU_ExpLin_sum_comb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.DRFlag
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (tanPull initSpan initSpan_le_of_tri)
open GlobalTheory GlobalTheory.FrameDescent
variable {K N : Type} [Field K] [AddCommGroup N] [Module K N] {m : ℕ}

theorem GlobalTheory.FrameDescent.sum_comb (P : Matrix (Fin m) (Fin m) K) (V : Fin m → N) (c : Fin m → K) :
    ∑ i, c i • ∑ j, P i j • V j = ∑ j, (Matrix.vecMul c P) j • V j := by sorry
