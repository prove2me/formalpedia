-- Prove2me | Theorems.hex_9b.hex_4c.Thm_GlobalTheory_HeckeTieCompare_isSplitPl_iff
-- name    : GlobalTheory.HeckeTieCompare.isSplitPl_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:57:53.158741+00:00
-- url     : https://prove2.me/theorems/9b4c9096-59d5-5534-b2ff-2b3153b0fbf7
-- title:
--   Hecke Tie Compare: is Split Pl iff
-- statement:
--   The Hecke Tie Compare construction uses the is Split Pl iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFamilyIffRationalHecke.lean#L45-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFamilyIffRationalHecke.lean#L45-L62

import Mathlib
import Definitions.hex_af.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RationalHeckeScalars
import Definitions.hex_ad.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNotMem
import Definitions.hex_81.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFamilyIffRationalHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.HeckeTieCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.FWT
  Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.RationalHeckeScalars
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
variable {WL : ℕ → Type} [∀ j, AddCommGroup (WL j)] [∀ j, Module D.what₂.LL (WL j)]
  (e : ∀ i : Fin D.R.m, WL ((i : ℕ) + 1) ≃ₗ[D.what₂.LL] (Fin (R.nW i) → D.what₂.LL))

theorem GlobalTheory.HeckeTieCompare.isSplitPl_iff (P : PlE D.host) :
    IsSplitPl D.host P ↔ Formalism.HermitianLatticesTheory.conjIdeal (K := D.host.E) P.asIdeal ≠ P.asIdeal := by sorry
