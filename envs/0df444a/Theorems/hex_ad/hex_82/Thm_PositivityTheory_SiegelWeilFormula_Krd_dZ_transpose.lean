-- Prove2me | Theorems.hex_ad.hex_82.Thm_PositivityTheory_SiegelWeilFormula_Krd_dZ_transpose
-- name    : PositivityTheory.SiegelWeilFormula.Krd.dZ_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:10:44.174518+00:00
-- url     : https://prove2.me/theorems/ad82e389-0d79-5750-b448-ca86798b7255
-- title:
--   Krd: d Z transpose
-- statement:
--   The Krd construction uses the d Z transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/DZTranspose.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/DZTranspose.lean#L26-L27

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_8c.hex_4a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DZTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd
variable {n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.Krd.dZ_transpose (a : ℂ) : (dZ n a)ᵀ = dZ n a := by sorry
