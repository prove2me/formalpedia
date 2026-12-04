-- Prove2me | Theorems.hex_a2.hex_f5.Thm_GlobalTheory_Mem_Col2_Splice_map_splice
-- name    : GlobalTheory.Mem.Col2.Splice.map_splice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:00:10.511409+00:00
-- url     : https://prove2.me/theorems/a2f56a60-8843-5770-869f-ee34c996c1f0
-- title:
--   Splice: map splice
-- statement:
--   The Splice construction uses the map splice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedInvMulLe.lean#L133-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedInvMulLe.lean#L133-L142

import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.Splice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
variable (hc : CMData F E)
local notation "σ" => Formalism.UG.sigR (CMData.sig hc) (FiniteAdeleRing (𝓞 F) F)
open Classical

theorem GlobalTheory.Mem.Col2.Splice.map_splice {n : ℕ} {P : HeightOneSpectrum (𝓞 E)} (hP : conjPrime₂ P ≠ P) (A B : Matrix (Fin n) (Fin n) (AfE F E))
    (w : HeightOneSpectrum (𝓞 E)) :
    (splice hc P A B).map (adAt F w) = if w = P ∨ conjPrime₂ w = P then B.map (adAt F w) else A.map (adAt F w) := by sorry
