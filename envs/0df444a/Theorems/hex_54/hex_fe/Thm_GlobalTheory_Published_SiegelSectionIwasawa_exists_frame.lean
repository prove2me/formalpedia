-- Prove2me | Theorems.hex_54.hex_fe.Thm_GlobalTheory_Published_SiegelSectionIwasawa_exists_frame
-- name    : GlobalTheory.Published.SiegelSectionIwasawa.exists_frame
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T02:43:47.496338+00:00
-- url     : https://prove2.me/theorems/54fe43e0-b3cb-553a-97e5-45934e524d9e
-- title:
--   Siegel Section Iwasawa: exists frame
-- statement:
--   The Siegel Section Iwasawa construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/SiegelSectionLeviMulEqAbsDetPow.lean#L143-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/SiegelSectionLeviMulEqAbsDetPow.lean#L143-L179

import Mathlib
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilize
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionAdeleRealComponentsCmType
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SphericalSectionOfMemCompact
import Definitions.hex_71.hex_d2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelSectionLeviMulEqAbsDetPow_457a9cbf5f122710
import Theorems.hex_47.hex_d0.Thm_Formalism_DivisionValues_ConjugateWeightGram_exists_frame
import Theorems.hex_cc.hex_de.Thm_GlobalTheory_AdelicU_SelfDual_exists_frame
import Theorems.hex_6d.hex_6f.Thm_GlobalTheory_DescentPairing_exists_frame
import Theorems.hex_05.hex_a0.Thm_GlobalTheory_InertIwasawaIso_exists_frame
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e7.hex_b9.Thm_GlobalTheory_LatticeMinuscule_exists_frame
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame
import Theorems.hex_02.hex_14.Thm_GlobalTheory_SplitFrame_exists_frame
import Theorems.hex_4b.hex_01.Thm_GlobalTheory_UnramSelfDual_exists_frame
import Theorems.hex_75.hex_07.Thm_GlobalTheory_VeryAmplePow_exists_frame
import Theorems.hex_32.hex_48.Thm_GlobalTheory_VolPairExists_exists_frame
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical ComplexOrder
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RegSch
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelSectionIwasawa
variable {D : D7}
variable {V V₀ : HSp D} {r : ℕ} (d : HypDec V V₀ r)

theorem GlobalTheory.Published.SiegelSectionIwasawa.exists_frame (l₀ : Lvl V₀) (h₀ : IsMaj V₀ l₀.c) : ∃ c : GL (Fin V.rank) (AE D), IsMaj V c ∧
    ∀ w, (adj (c⁻¹).1 ⬝ (c⁻¹).1 : Mx D V.rank V.rank).map (compInf D.host.F D.host.E w) =
      (adj d.pX ⬝ d.pX + adj d.p0 ⬝ (l₀.form ⬝ d.p0) + adj d.pY ⬝ d.pY : Mx D V.rank V.rank).map
        (compInf D.host.F D.host.E w) := by sorry
