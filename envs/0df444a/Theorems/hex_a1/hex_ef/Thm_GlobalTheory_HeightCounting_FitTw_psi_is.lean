-- Prove2me | Theorems.hex_a1.hex_ef.Thm_GlobalTheory_HeightCounting_FitTw_psi_is
-- name    : GlobalTheory.HeightCounting.FitTw.psi_is
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:41:05.616895+00:00
-- url     : https://prove2.me/theorems/a1efa3c8-b24a-564e-8dac-b949c0109a99
-- title:
--   Fit Tw: psi is
-- statement:
--   The Fit Tw construction uses the psi is property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValSqNonsplit.lean#L177-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValSqNonsplit.lean#L177-L180

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_e2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedHeckeCharIdeleValueUniformiser
import Definitions.hex_18.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSqNonsplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FitTw
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain Neutral.B1

theorem GlobalTheory.HeightCounting.FitTw.psi_is {D : D7} {cf : CharFrame D} {C : NChoice D} (tp : TupTied D cf C) (nct : NChTie D C) (a : D.nd.Loc) :
    IsPsi (D.nd.l a) (D.nd.Q a) (tp.psi (D.nd.w a)) := by sorry
