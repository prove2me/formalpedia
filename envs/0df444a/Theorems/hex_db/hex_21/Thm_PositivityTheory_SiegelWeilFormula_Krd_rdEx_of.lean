-- Prove2me | Theorems.hex_db.hex_21.Thm_PositivityTheory_SiegelWeilFormula_Krd_rdEx_of
-- name    : PositivityTheory.SiegelWeilFormula.Krd.rdEx_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:06:59.758478+00:00
-- url     : https://prove2.me/theorems/db21de8f-f7f8-5fd4-90fb-4f9fc91d4319
-- title:
--   Krd: rd Ex of
-- statement:
--   The Krd construction uses the rd Ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/RdExOf.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/RdExOf.lean#L29-L38

import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
import Definitions.hex_ce.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_RdExOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd

theorem PositivityTheory.SiegelWeilFormula.Krd.rdEx_of (h1 : EpsEx) (h2 : FrEx) (h3 : IotaEx) : RDEx := by sorry
