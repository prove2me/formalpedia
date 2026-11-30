-- Prove2me | Theorems.hex_a4.hex_90.Thm_P2M_GlobalTheory_TwSys_ResidualCompare_atLevel__of_atLevel__89d9968f03de
-- name    : P2M_GlobalTheory_TwSys_ResidualCompare_atLevel__of_atLevel__89d9968f03de
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:52:25.598324+00:00
-- url     : https://prove2.me/theorems/a4908403-23a8-5a88-a1c0-53e312acaf35
-- title:
--   P2 M Global Theory Tw Sys Residual Compare at Level  of at Level  89d9968f03de: P2 M Global Theory Tw Sys Residual Compare at Level  of at Level  89d9968f03de
-- statement:
--   The P2 M Global Theory Tw Sys Residual Compare at Level  of at Level  89d9968f03de construction uses the P2 M Global Theory Tw Sys Residual Compare at Level  of at Level  89d9968f03de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualBoundOfBoundOnSets.lean#L83-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualBoundOfBoundOnSets.lean#L83-L106

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualBoundAdmissible
import Definitions.hex_d2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfBoundOnSets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open GlobalTheory.IndefiniteRowSideFullHecke.ResidualBoundAdmissible
open GlobalTheory GlobalTheory.TwSys GlobalTheory.TwSys.ResidualCompare
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable (bkP : BKPh X)

theorem P2M_GlobalTheory_TwSys_ResidualCompare_atLevel__of_atLevel__89d9968f03de {i : X.Tw} {T : Set (X.Sig i)} {R n M : ℕ} (hM : 1 ≤ M) (h : AtLevel₁ bkP i T R n M) :
    AtLevel₂ bkP i T R n M := by sorry

alias «GlobalTheory».«TwSys».«ResidualCompare».«atLevel₂_of_atLevel₁» := P2M_GlobalTheory_TwSys_ResidualCompare_atLevel__of_atLevel__89d9968f03de
