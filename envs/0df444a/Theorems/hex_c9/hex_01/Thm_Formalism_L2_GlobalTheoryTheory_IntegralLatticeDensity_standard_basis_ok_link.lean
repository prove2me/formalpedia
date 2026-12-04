-- Prove2me | Theorems.hex_c9.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_standard_basis_ok_link
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.standard_basis_ok_link
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:48:47.08137+00:00
-- url     : https://prove2.me/theorems/c9013ff5-d9e0-5fb8-9510-33da82d887b9
-- title:
--   Integral Lattice Density: standard basis ok link
-- statement:
--   The Integral Lattice Density construction uses the standard basis ok link property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/ProvisionExtensionLink.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/ProvisionExtensionLink.lean#L36-L36

import Mathlib
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_30.hex_39.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ProvisionExtensionLink
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.FrobeniusOrbits Classical

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.standard_basis_ok_link : LinkStdOK := by sorry
