-- Prove2me | Theorems.hex_d7.hex_11.Thm_GlobalTheory_CompanionTheory_LeibOrd_Main_mcast_mcast
-- name    : GlobalTheory.CompanionTheory.LeibOrd.Main.mcast_mcast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:17:56.818514+00:00
-- url     : https://prove2.me/theorems/d7119e77-234d-5c99-a262-ade6c5771979
-- title:
--   Main: mcast mcast
-- statement:
--   The Main construction uses the mcast mcast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeibnizOrderOfExactSequences.lean#L108-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeibnizOrderOfExactSequences.lean#L108-L110

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_b3.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicExtensionExactStatement
import Definitions.hex_4a.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPreservesIsomorphismStatement
import Definitions.hex_15.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PsiPreservesIsomorphismStatement
import Definitions.hex_a0.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductRankZeroTrivialStatement
import Definitions.hex_27.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductLeftRankZeroStatement
import Definitions.hex_b5.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionProductRankZeroLeftStatement
import Definitions.hex_27.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionProductRankZeroRightStatement
import Definitions.hex_e5.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIsoStatement
import Definitions.hex_27.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistProductDistributesStatement
import Definitions.hex_a2.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistTwistAddStatement
import Definitions.hex_00.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiltrationStatement
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeibnizOrderOfExactSequences
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd
open GlobalTheory.CompanionTheory.LeibOrd.Main
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LeibOrd.Main.mcast_mcast {a b c : ℕ} (e : a = b) (e' : b = c) (X : MRep k a) :
    mcast e' (mcast e X) = mcast (e.trans e') X := by sorry
