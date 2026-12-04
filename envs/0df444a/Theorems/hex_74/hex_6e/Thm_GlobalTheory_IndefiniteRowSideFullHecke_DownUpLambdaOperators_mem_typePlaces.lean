-- Prove2me | Theorems.hex_74.hex_6e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DownUpLambdaOperators_mem_typePlaces
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DownUpLambdaOperators.mem_typePlaces
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:09:51.039729+00:00
-- url     : https://prove2.me/theorems/746e9e8a-7e3f-54c9-b93d-19c9f101f84c
-- title:
--   Down Up Lambda Operators: mem type Places
-- statement:
--   The Down Up Lambda Operators construction uses the mem type Places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/DownUpLambdaOperators.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/DownUpLambdaOperators.lean#L20-L22

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DownUpLambdaOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField IsDedekindDomain
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DownUpLambdaOperators

theorem GlobalTheory.IndefiniteRowSideFullHecke.DownUpLambdaOperators.mem_typePlaces (D : D7) (v : HeightOneSpectrum (𝓞 D.host.F)) :
    v ∈ typePlaces D ↔ ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal := by sorry
