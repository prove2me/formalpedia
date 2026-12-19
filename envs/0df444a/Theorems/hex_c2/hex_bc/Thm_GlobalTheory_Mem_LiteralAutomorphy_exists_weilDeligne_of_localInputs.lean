-- Prove2me | Theorems.hex_c2.hex_bc.Thm_GlobalTheory_Mem_LiteralAutomorphy_exists_weilDeligne_of_localInputs
-- name    : GlobalTheory.Mem.LiteralAutomorphy.exists_weilDeligne_of_localInputs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:48:58.72948+00:00
-- url     : https://prove2.me/theorems/c2bc2891-6f33-528a-add8-cc4ce43a3dc5
-- title:
--   Literal Automorphy: exists weil Deligne of local Inputs
-- statement:
--   The Literal Automorphy construction uses the exists weil Deligne of local Inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ExistsWeilDeligneOfLocalInputs.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ExistsWeilDeligneOfLocalInputs.lean#L9-L15

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_b4.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilExistenceOfInputs
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_73.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ExistsWeilDeligneOfLocalInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.RowEx GlobalTheory.Mem.LiteralAutomorphy
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiteralAutomorphy

theorem GlobalTheory.Mem.LiteralAutomorphy.exists_weilDeligne_of_localInputs (hP : _root_.GlobalTheory.FunPr.ThetaLocalInputs) : WeilEx := by sorry
