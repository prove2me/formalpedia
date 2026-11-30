-- Prove2me | Theorems.hex_99.hex_bf.Thm_GlobalTheory_CompanionTheory_Sa2Prod_propProd
-- name    : GlobalTheory.CompanionTheory.Sa2Prod.propProd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:13:09.509196+00:00
-- url     : https://prove2.me/theorems/99bf432a-5a60-5615-8bd5-900679371967
-- title:
--   Sa2 Prod: prop Prod
-- statement:
--   The Sa2 Prod construction uses the prop Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxProduct.lean#L258-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxProduct.lean#L258-L266

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Sa2Prod

theorem GlobalTheory.CompanionTheory.Sa2Prod.propProd : Sa2.PropProd := by sorry
