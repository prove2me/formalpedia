-- Prove2me | Theorems.hex_d2.hex_95.Thm_UpperTheory_V_Z_Sym_Glob_embEx
-- name    : UpperTheory.V.Z.Sym.Glob.embEx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:28:18.482128+00:00
-- url     : https://prove2.me/theorems/d2958a8a-f252-5600-bfee-5a950d32ff23
-- title:
--   Glob: emb Ex
-- statement:
--   The Glob construction uses the emb Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/ScalarTuples/GlobNegOne.lean#L54-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/ScalarTuples/GlobNegOne.lean#L54-L102

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_d2.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_NormEx
import Definitions.hex_4c.hex_00.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_TendstoUnderCofinite
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_b8.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormIndexQuadratic
import Definitions.hex_5f.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_GlobNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob

theorem UpperTheory.V.Z.Sym.Glob.embEx :
    UpperTheory.V.Z.Sym.Glob.EmbEx := by sorry
