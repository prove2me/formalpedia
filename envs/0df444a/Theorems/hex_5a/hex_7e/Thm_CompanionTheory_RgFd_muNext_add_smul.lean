-- Prove2me | Theorems.hex_5a.hex_7e.Thm_CompanionTheory_RgFd_muNext_add_smul
-- name    : CompanionTheory.RgFd.muNext_add_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:59:44.312422+00:00
-- url     : https://prove2.me/theorems/5a7eb991-9bd8-5ae8-bd5f-cf55368fb149
-- title:
--   Rg Fd: mu Next add smul
-- statement:
--   The Rg Fd construction uses the mu Next add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/FormalDegrees/ArchimedeanFormalDegrees/PositiveConjugation/PhiMul.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/FormalDegrees/ArchimedeanFormalDegrees/PositiveConjugation/PhiMul.lean#L24-L27

import Definitions.hex_50.hex_86.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_HlamStable
import Definitions.hex_84.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiFacts
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_52.hex_ed.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_PositiveConjugation_PhiMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped ComplexOrder
open CompanionTheory CompanionTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem CompanionTheory.RgFd.muNext_add_smul (μ D : Fin n → ℤ) (t : ℤ) (i : Fin n) :
    muNext (μ + t • D) i = muNext μ i + t * muNext D i := by sorry
