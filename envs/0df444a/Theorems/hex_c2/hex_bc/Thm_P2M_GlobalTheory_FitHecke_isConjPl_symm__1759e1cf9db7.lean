-- Prove2me | Theorems.hex_c2.hex_bc.Thm_P2M_GlobalTheory_FitHecke_isConjPl_symm__1759e1cf9db7
-- name    : P2M_GlobalTheory_FitHecke_isConjPl_symm__1759e1cf9db7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:06:14.454065+00:00
-- url     : https://prove2.me/theorems/c2bc6b57-71d0-5652-88de-2ddd0a31f7a5
-- title:
--   P2 M Global Theory Fit Hecke is Conj Pl symm  1759e1cf9db7: P2 M Global Theory Fit Hecke is Conj Pl symm  1759e1cf9db7
-- statement:
--   The P2 M Global Theory Fit Hecke is Conj Pl symm  1759e1cf9db7 construction uses the P2 M Global Theory Fit Hecke is Conj Pl symm  1759e1cf9db7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L71-L72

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
variable {R : Ranks}

theorem P2M_GlobalTheory_FitHecke_isConjPl_symm__1759e1cf9db7 {H : Host R} {P P' : PlE H} (h : IsConjPl H P P') : IsConjPl H P' P := by sorry

alias «GlobalTheory».«FitHecke».«isConjPl_symm'» := P2M_GlobalTheory_FitHecke_isConjPl_symm__1759e1cf9db7
