-- Prove2me | Theorems.hex_c1.hex_00.Thm_GlobalTheory_ULie_Before_trans
-- name    : GlobalTheory.ULie.Before.trans
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:23:51.573502+00:00
-- url     : https://prove2.me/theorems/c100b594-a289-5ada-90a5-c59ae4dee373
-- title:
--   Before: trans
-- statement:
--   The Before construction uses the trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ULieDefs.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ULieDefs.lean#L23-L27

import Mathlib
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Definitions.hex_59.hex_76.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ULieDefs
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
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open GlobalTheory.Orb (archMat)
open GlobalTheory GlobalTheory.ULie

theorem GlobalTheory.ULie.Before.trans {r : ℕ} {S : Finset (Fin r)} {n : ℕ} {p q s : Fin n} (h : Before S n p q) (h' : Before S n q s) :
    Before S n p s := by sorry
