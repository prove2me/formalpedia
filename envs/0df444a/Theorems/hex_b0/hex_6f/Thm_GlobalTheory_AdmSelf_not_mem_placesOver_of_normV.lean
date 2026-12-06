-- Prove2me | Theorems.hex_b0.hex_6f.Thm_GlobalTheory_AdmSelf_not_mem_placesOver_of_normV
-- name    : GlobalTheory.AdmSelf.not_mem_placesOver_of_normV
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:15:44.270764+00:00
-- url     : https://prove2.me/theorems/b06fe311-0aab-55ea-add4-08f96405fdfd
-- title:
--   Adm Self: not mem places Over of norm V
-- statement:
--   The Adm Self construction uses the not mem places Over of norm V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleConjugatePairPlacesEqSelfOfGoodChars.lean#L9-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleConjugatePairPlacesEqSelfOfGoodChars.lean#L9-L28

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleConjugatePairPlacesEqSelfOfGoodChars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdmSelf

theorem GlobalTheory.AdmSelf.not_mem_placesOver_of_normV {D : D7} {l M : ℕ} (hM : 0 < M) {P : Pl D.host.E}
    (h : normV P % (2 * l ^ M) = 1) : P ∉ placesOver D.host.E l := by sorry
