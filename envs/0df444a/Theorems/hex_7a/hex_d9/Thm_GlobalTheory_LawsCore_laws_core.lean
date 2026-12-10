-- Prove2me | Theorems.hex_7a.hex_d9.Thm_GlobalTheory_LawsCore_laws_core
-- name    : GlobalTheory.LawsCore.laws_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:21:34.817744+00:00
-- url     : https://prove2.me/theorems/7ad97d76-2926-580f-ab81-2d9895b4f053
-- title:
--   Laws Core: laws core
-- statement:
--   The Laws Core construction uses the laws core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LawsCore.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LawsCore.lean#L13-L19

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_ea.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelLiftModuliLawsOfCore
import Definitions.hex_6a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliLawsOfPrincipalLevelFieldOfDefinition
import Definitions.hex_90.hex_6e.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_W0EqOfRtEq
import Definitions.hex_b7.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtMain
import Definitions.hex_03.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LawsCore
import Theorems.hex_b2.hex_8d.Thm_GlobalTheory_LevGeo_laws_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
open GlobalTheory GlobalTheory.LawsCore

theorem GlobalTheory.LawsCore.laws_core : ∀ (D : D7) (T : CoreJ D), LawsJ T → ∀ j, InR D j → FnAlgClosed (T.Q.Xo j) T.Q.c →
    Laws (T.U j) (xiR D) := by sorry
