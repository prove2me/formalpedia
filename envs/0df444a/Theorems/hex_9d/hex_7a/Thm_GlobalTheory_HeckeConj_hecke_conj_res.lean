-- Prove2me | Theorems.hex_9d.hex_7a.Thm_GlobalTheory_HeckeConj_hecke_conj_res
-- name    : GlobalTheory.HeckeConj.hecke_conj_res
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:18:38.653482+00:00
-- url     : https://prove2.me/theorems/9d7a8036-844b-509b-b35f-3ed220d2884b
-- title:
--   Hecke Conj: hecke conj res
-- statement:
--   The Hecke Conj construction uses the hecke conj res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousAlg.lean#L31-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousAlg.lean#L31-L54

import Mathlib
import Definitions.hex_ca.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitFrames
import Definitions.hex_7a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.LocWeil
open Formalism.MainNotions.KudlaSiegelWeil (Pl FinF FinE FF Over Split LocW Restr IntV)
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures (ConjIsom basConj omTens toHom)
open Formalism.IndefR.Datum (IsHalf IsLatVac)
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeConj

theorem GlobalTheory.HeckeConj.hecke_conj_res : ∀ (D : D7) (χ : IdC D), IsHeckeChar D χ → IsHeckeChar D (χ.comp (conjId D)) ∧ (∀ τ a, HasInfExp D χ τ a → HasInfExp D (χ.comp (conjId D)) τ (-a)) ∧ IsHeckeCharF D (χ.comp (idF D)) := by sorry
