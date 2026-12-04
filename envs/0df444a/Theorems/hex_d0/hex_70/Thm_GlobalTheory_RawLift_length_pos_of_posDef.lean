-- Prove2me | Theorems.hex_d0.hex_70.Thm_GlobalTheory_RawLift_length_pos_of_posDef
-- name    : GlobalTheory.RawLift.length_pos_of_posDef
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:52:33.85826+00:00
-- url     : https://prove2.me/theorems/d070e3e0-38c2-5355-abda-e06fc6483004
-- title:
--   Raw Lift: length pos of pos Def
-- statement:
--   The Raw Lift construction uses the length pos of pos Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LengthPosOfPosDef.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LengthPosOfPosDef.lean#L87-L90

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_d9.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfChar
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RawLift
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.RawLift.length_pos_of_posDef {V : HSp D} (hs : V.SigOK) (hp : V.IsPosDef) (τ : D.host.E →+* ℂ)
    (hτ : ∀ a, τ (star a) = (starRingEnd ℂ) (τ a)) (x : V.V) (hx : x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ τ (V.hT x x) = (c : ℂ) := by sorry
