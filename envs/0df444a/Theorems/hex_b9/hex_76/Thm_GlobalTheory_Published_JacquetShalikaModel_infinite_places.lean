-- Prove2me | Theorems.hex_b9.hex_76.Thm_GlobalTheory_Published_JacquetShalikaModel_infinite_places
-- name    : GlobalTheory.Published.JacquetShalikaModel.infinite_places
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:06:40.027265+00:00
-- url     : https://prove2.me/theorems/b976deff-79c1-414e-aa5f-e5117556508d
-- title:
--   Jacquet Shalika Model: infinite places
-- statement:
--   The Jacquet Shalika Model construction uses the infinite places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsUnitaryAbsPow.lean#L17-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsUnitaryAbsPow.lean#L17-L43

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_72.hex_67.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsUnitaryAbsPow_0c90422010a3e15b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.LFun GlobalTheory.CuspRep GlobalTheory.HeckeGal.Model
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.JacquetShalikaModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
open NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
omit [IsTotallyComplex E]

theorem GlobalTheory.Published.JacquetShalikaModel.infinite_places : Infinite (HeightOneSpectrum (𝓞 E)) := by sorry
