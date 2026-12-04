-- Prove2me | Theorems.hex_ac.hex_ec.Thm_LateralTheory_E_LeafProjModelPfImm_LeafProjModel_of
-- name    : LateralTheory.E.LeafProjModelPfImm.LeafProjModel_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:02:34.216046+00:00
-- url     : https://prove2.me/theorems/acec950e-85c4-560f-8b5c-c8133589a0ca
-- title:
--   Leaf Proj Model Pf Imm: Leaf Proj Model of
-- statement:
--   The Leaf Proj Model Pf Imm construction uses the Leaf Proj Model of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjModelPfImm.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafProjModelPfImm.lean#L72-L73

import Definitions.hex_b3.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPf
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_53.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPfImm
import Theorems.hex_c9.hex_fd.Thm_LateralTheory_E_LeafProjModelPf_LeafProjModel_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG)
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs
open LateralTheory LateralTheory.E LateralTheory.E.LeafProjModelPfImm

theorem LateralTheory.E.LeafProjModelPfImm.LeafProjModel_of : LateralTheory.E.LeafCloseBCut.LeafProjModel := by sorry
