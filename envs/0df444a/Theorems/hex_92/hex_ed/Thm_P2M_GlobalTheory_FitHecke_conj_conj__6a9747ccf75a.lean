-- Prove2me | Theorems.hex_92.hex_ed.Thm_P2M_GlobalTheory_FitHecke_conj_conj__6a9747ccf75a
-- name    : P2M_GlobalTheory_FitHecke_conj_conj__6a9747ccf75a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:02:41.788852+00:00
-- url     : https://prove2.me/theorems/92edb3e5-faca-5274-ad14-a21c78d44b44
-- title:
--   P2 M Global Theory Fit Hecke conj conj  6a9747ccf75a: P2 M Global Theory Fit Hecke conj conj  6a9747ccf75a
-- statement:
--   The P2 M Global Theory Fit Hecke conj conj  6a9747ccf75a construction uses the P2 M Global Theory Fit Hecke conj conj  6a9747ccf75a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L65-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L65-L69

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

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
variable {R : Ranks}

theorem P2M_GlobalTheory_FitHecke_conj_conj__6a9747ccf75a (H : Host R) (x : H.E) : H.conj (H.conj x) = x := by sorry

alias «GlobalTheory».«FitHecke».«conj_conj'» := P2M_GlobalTheory_FitHecke_conj_conj__6a9747ccf75a
