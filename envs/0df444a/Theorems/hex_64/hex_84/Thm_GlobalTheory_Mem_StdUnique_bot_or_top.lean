-- Prove2me | Theorems.hex_64.hex_84.Thm_GlobalTheory_Mem_StdUnique_bot_or_top
-- name    : GlobalTheory.Mem.StdUnique.bot_or_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:18:29.870481+00:00
-- url     : https://prove2.me/theorems/64845bf2-0e7f-582c-b2d8-9b3ff5da166f
-- title:
--   Std Unique: bot or top
-- statement:
--   The Std Unique construction uses the bot or top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StdSideUnique.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StdSideUnique.lean#L32-L39

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_96.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosureUnitary
import Definitions.hex_4c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdSideUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Col Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.StdUnique
variable {D : D7} {V : HSp D} (c : CoefA V) (hc : c.Is)
include hc

theorem GlobalTheory.Mem.StdUnique.bot_or_top (U : Submodule ℂ c.W) (hU : ∀ γ ∈ GQ V, ∀ w ∈ U, c.ρ γ w ∈ U) : U = ⊥ ∨ U = ⊤ := by sorry
