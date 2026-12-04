-- Prove2me | Theorems.hex_52.hex_89.Thm_P2M_GlobalTheory_FitHecke_jMt_inj__181aa7406952
-- name    : P2M_GlobalTheory_FitHecke_jMt_inj__181aa7406952
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:02:30.812477+00:00
-- url     : https://prove2.me/theorems/52894c5a-4991-5493-a5a0-58f15846485f
-- title:
--   P2 M Global Theory Fit Hecke j Mt inj  181aa7406952: P2 M Global Theory Fit Hecke j Mt inj  181aa7406952
-- statement:
--   The P2 M Global Theory Fit Hecke j Mt inj  181aa7406952 construction uses the P2 M Global Theory Fit Hecke j Mt inj  181aa7406952 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L79-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L79-L92

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FitHecke
variable {D : D7} {M : MtFam D}

theorem P2M_GlobalTheory_FitHecke_jMt_inj__181aa7406952 (μ : D.what₂.Tup) (j : ℕ) : Function.Injective (D.what₂.jMt μ j) := by sorry

alias «GlobalTheory».«FitHecke».«jMt_inj'» := P2M_GlobalTheory_FitHecke_jMt_inj__181aa7406952
