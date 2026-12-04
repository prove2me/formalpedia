-- Prove2me | Theorems.hex_9a.hex_7e.Thm_GlobalTheory_T_not_unramAt_mu_div_chi_at_base_place
-- name    : GlobalTheory.T.not_unramAt_mu_div_chi_at_base_place
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:30:57.044889+00:00
-- url     : https://prove2.me/theorems/9a7e2eb7-6bcf-5a99-9af0-4481fc9d801e
-- title:
--   T: not unram At mu div chi at base place
-- statement:
--   The T construction uses the not unram At mu div chi at base place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleCharacterQuotientNotUnramifiedAtBasePlaceIdStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleCharacterQuotientNotUnramifiedAtBasePlaceIdStatement.lean#L10-L11

import Mathlib
import Definitions.hex_a9.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCharacterQuotientNotUnramifiedAtBasePlaceId
import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_e4.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCharacterQuotientNotUnramifiedAtBasePlaceIdStatement
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.SqTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.not_unramAt_mu_div_chi_at_base_place : ∀ {D : D7} {T : Type} {Lc : LevCh D T} {sc : Consts} (G : GridData Lc sc) (μ₀ : T), Lc.Is μ₀ → ∀ (t : T) (v : HeightOneSpectrum (𝓞 D.host.F)) (e : AF D.host.F), IsPlaceIdem D v e → v = G.pl.v0 → ∀ i j : Fin D.R.m, ¬ GlobalTheory.WeilParts.UnramAt e (Lc.mu t (j + 1) / G.ch.chi (D.R.m - i)) := by sorry
