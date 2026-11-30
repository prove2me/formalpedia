-- Prove2me | Theorems.hex_6c.hex_96.Thm_GlobalTheory_Ker_DCos_CongH_conj
-- name    : GlobalTheory.Ker.DCos.CongH.conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:45:33.791334+00:00
-- url     : https://prove2.me/theorems/6c96a67b-1a5c-5adc-8ac9-a6d968fc4c78
-- title:
--   Cong H: conj
-- statement:
--   The Cong H construction uses the conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsDvdCoprimeMulPow.lean#L95-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsDvdCoprimeMulPow.lean#L95-L111

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.DCos
variable {R : Type} [CommRing R] {k : ℕ}

theorem GlobalTheory.Ker.DCos.CongH.conj {H : AddSubgroup (Fin k → R)} {M : ℕ} {m : Matrix (Fin k) (Fin k) R} (c : R →+* R)
    (hc : ∀ z, c (c z) = z) (hH : ∀ u ∈ H, (fun i => c (u i)) ∈ H) (h : CongH H M m) :
    CongH H M (m.map c) := by sorry
