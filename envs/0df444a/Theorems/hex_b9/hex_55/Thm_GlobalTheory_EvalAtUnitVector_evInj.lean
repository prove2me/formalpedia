-- Prove2me | Theorems.hex_b9.hex_55.Thm_GlobalTheory_EvalAtUnitVector_evInj
-- name    : GlobalTheory.EvalAtUnitVector.evInj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:46:18.412788+00:00
-- url     : https://prove2.me/theorems/b9554b29-d858-5c69-9c43-14e4847f5720
-- title:
--   Eval At Unit Vector: ev Inj
-- statement:
--   The Eval At Unit Vector construction uses the ev Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IpMSelfEqZero.lean#L24-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IpMSelfEqZero.lean#L24-L34

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_a6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IpMSelfEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.EvalAtUnitVector

theorem GlobalTheory.EvalAtUnitVector.evInj {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} (T : CoreJ D)
    [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
    (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec) (he : R.models_HW)
    (hv : ∀ i σ, IsChosenExtremalVector R i σ (v₀ i σ)) : EvInj T R v₀ := by sorry
