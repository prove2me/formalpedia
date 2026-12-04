-- Prove2me | Theorems.hex_90.hex_f8.Thm_GlobalTheory_OnRankAlg_exists_smul_mem_of_mem_span
-- name    : GlobalTheory.OnRankAlg.exists_smul_mem_of_mem_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:21:39.525396+00:00
-- url     : https://prove2.me/theorems/90f8cb62-7105-55ca-90c3-8947882f9ee7
-- title:
--   On Rank Alg: exists smul mem of mem span
-- statement:
--   The On Rank Alg construction uses the exists smul mem of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenlatticeLocalContainmentAtPairs.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenlatticeLocalContainmentAtPairs.lean#L25-L33

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraAlt
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenlatticeLocalContainmentAtPairs
import Theorems.hex_93.hex_a8.Thm_GlobalTheory_SpanScalarMembership_exists_smul_mem_of_mem_span
import Theorems.hex_98.hex_0d.Thm_GlobalTheory_TransLattice_exists_smul_mem_of_mem_span
import Theorems.hex_14.hex_29.Thm_GlobalTheory_TransLoc_exists_smul_mem_of_mem_span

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
open GlobalTheory GlobalTheory.OnRankAlg
variable {K : Type} [Field K] [NumberField K]
variable {Z : Type} [AddCommGroup Z] [Module K Z] [Module (𝓞 K) Z] [IsScalarTower (𝓞 K) K Z]

theorem GlobalTheory.OnRankAlg.exists_smul_mem_of_mem_span {A : Submodule (𝓞 K) Z} {x : Z} (hx : x ∈ Submodule.span K (A : Set Z)) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ d • x ∈ A := by sorry
