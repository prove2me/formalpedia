-- Prove2me | Theorems.hex_90.hex_5c.Thm_GlobalTheory_SeriesTie_nonempty_algHom_of_isIntegral
-- name    : GlobalTheory.SeriesTie.nonempty_algHom_of_isIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:57:55.470182+00:00
-- url     : https://prove2.me/theorems/905c8faa-139e-5192-8d77-58031e2fccc6
-- title:
--   Series Tie: nonempty alg Hom of is Integral
-- statement:
--   The Series Tie construction uses the nonempty alg Hom of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyAlgHomOfIsIntegral.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyAlgHomOfIsIntegral.lean#L19-L31

import Mathlib
import Definitions.hex_98.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeRealRdIff
import Definitions.hex_b2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyAlgHomOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries
open Formalism.IndefR.Links
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.SeriesTie.nonempty_algHom_of_isIntegral (R S κ : Type) [CommRing R] [CommRing S] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    [FaithfulSMul R S] [Field κ] [IsAlgClosed κ] [Algebra R κ] : Nonempty (S →ₐ[R] κ) := by sorry
