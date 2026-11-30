-- Prove2me | Theorems.hex_6c.hex_e3.Thm_P2M_GlobalTheory_TwSys_ResidualCompare_AtLevel__mono_a6b734707760
-- name    : P2M_GlobalTheory_TwSys_ResidualCompare_AtLevel__mono_a6b734707760
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:58:30.993571+00:00
-- url     : https://prove2.me/theorems/6ce34499-e8db-4186-b9ca-43b63d195e01
-- title:
--   P2 M Global Theory Tw Sys Residual Compare At Level  mono a6b734707760: P2 M Global Theory Tw Sys Residual Compare At Level  mono a6b734707760
-- statement:
--   The P2 M Global Theory Tw Sys Residual Compare At Level  mono a6b734707760 construction uses the P2 M Global Theory Tw Sys Residual Compare At Level  mono a6b734707760 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualBoundOfBoundOnSets.lean#L142-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualBoundOfBoundOnSets.lean#L142-L146

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualBoundAdmissible
import Definitions.hex_d2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualBoundOfBoundOnSets
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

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

theorem P2M_GlobalTheory_TwSys_ResidualCompare_AtLevel__mono_a6b734707760 {i : X.Tw} {T T' : Set (X.Sig i)} {R n M : ℕ} (hT : T' ⊆ T) (h : AtLevel₁ bkP i T R n M) :
    AtLevel₁ bkP i T' R n M := by sorry

alias «GlobalTheory».«TwSys».«ResidualCompare».«AtLevel₁».«mono» := P2M_GlobalTheory_TwSys_ResidualCompare_AtLevel__mono_a6b734707760
