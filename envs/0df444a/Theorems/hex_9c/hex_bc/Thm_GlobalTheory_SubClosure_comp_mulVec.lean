-- Prove2me | Theorems.hex_9c.hex_bc.Thm_GlobalTheory_SubClosure_comp_mulVec
-- name    : GlobalTheory.SubClosure.comp_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T08:20:26.888581+00:00
-- url     : https://prove2.me/theorems/9cbc759c-8fec-5bad-90b4-af61411791df
-- title:
--   Sub Closure: comp mul Vec
-- statement:
--   The Sub Closure construction uses the comp mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyClosureOfEmbedding.lean#L68-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyClosureOfEmbedding.lean#L68-L69

import Mathlib
import Definitions.hex_af.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineOpenChartCompStructureEqSpMap
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueLiftSpecOfIsLocalizationAway
import Definitions.hex_38.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLeftInverseOfFibrewiseInjectiveStatement
import Definitions.hex_5e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNormalMvPolynomialOfIsNormalStatement
import Definitions.hex_48.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineChartOfLeftInverseMatrixStatement
import Definitions.hex_bf.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsClosedSubschemeOpenPiecesStatement
import Definitions.hex_d2.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteNormalFlatClosureStatement
import Definitions.hex_70.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointsOfClosureInProjectiveSpaceStatement
import Definitions.hex_56.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyClosureOfEmbedding
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_7f.hex_ff.Thm_GlobalTheory_FlagMod_ev_spMap
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_75.hex_97.Thm_GlobalTheory_FrameCmp_ev_spMap
import Theorems.hex_ee.hex_00.Thm_GlobalTheory_SS_WtRat_ev_spMap
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp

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
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.DRFlag GlobalTheory.ProjSpace
open GlobalTheory.FlagMod (ev ev_spMap le_preimage_comp)
open GlobalTheory GlobalTheory.SubClosure
variable {O S S' : Type} [CommRing O] [CommRing S] [CommRing S'] {N : ℕ}

theorem GlobalTheory.SubClosure.comp_mulVec {m n : ℕ} (ψ : S →+* S') (Q : Matrix (Fin m) (Fin n) S) (v : Fin n → S) :
    ψ ∘ Q.mulVec v = (Q.map ψ).mulVec (ψ ∘ v) := by sorry
