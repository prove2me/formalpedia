-- Prove2me | Theorems.hex_ca.hex_7c.Thm_Formalism_IndefR_Fock_KV_tauE_injective
-- name    : Formalism.IndefR.Fock.KV.tauE_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:14:12.586926+00:00
-- url     : https://prove2.me/theorems/ca7c3f79-3e7b-560e-b095-3a3a9d4c8a4a
-- title:
--   KV: tau E injective
-- statement:
--   The KV construction uses the tau E injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ParabolicAtStandardWeylElement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ParabolicAtStandardWeylElement.lean#L15-L16

import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Definitions.hex_12.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_MultGood
import Definitions.hex_ed.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjLemmas
import Definitions.hex_98.hex_63.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ParabolicAtStandardWeylElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.FrobeniusOrbits Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Links Formalism.IndefR.Mult Finset
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.KV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fock.KV.tauE_injective {τ ρ : D.what₂.Tau} (h : tauE D τ = tauE D ρ) : τ = ρ := by sorry
