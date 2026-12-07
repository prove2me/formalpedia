-- Prove2me | Theorems.hex_a6.hex_0b.Thm_GlobalTheory_Mem_Col2_Splice_exists_splice
-- name    : GlobalTheory.Mem.Col2.Splice.exists_splice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:00:23.164731+00:00
-- url     : https://prove2.me/theorems/a60bea46-8e6f-5769-b29b-db28d4371a67
-- title:
--   Splice: exists splice
-- statement:
--   The Splice construction uses the exists splice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedInvMulLe.lean#L146-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValuedInvMulLe.lean#L146-L272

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

theorem GlobalTheory.Mem.Col2.Splice.exists_splice : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) (ST SG Q : Finset (HeightOneSpectrum (𝓞 E))), ∀ (h : GL (Fin n) (AfE F E)) (X X0 : DecoF E n ST SG Q) (P : ST), Disjoint ST SG → Disjoint ST Q → Disjoint SG Q → (∀ w ∈ uSG ST (uSG SG Q), conjPrime₂ w ∉ uSG ST (uSG SG Q)) → IsPtOf hc h X → (∀ w : HeightOneSpectrum (𝓞 E), w ≠ P.1 → w ≠ conjPrime₂ P.1 → Formalism.HermitianLatticesTheory.localization₂ w.asIdeal X0.deco.1.N = Formalism.HermitianLatticesTheory.localization₂ w.asIdeal X.deco.1.N) → (∀ P' : ST, P' ≠ P → X0.deco.1.f P' = X.deco.1.f P') → X0.deco.1.be = X.deco.1.be → X0.fr = X.fr → ∃ ε ∈ Formalism.L2.Herm.UstdAf hc n, (∀ w : HeightOneSpectrum (𝓞 E), w ≠ P.1 → w ≠ conjPrime₂ P.1 → ∀ i j, adAt F w (ε.1 i j) = if i = j then 1 else 0) ∧ IsPtOf hc (h * ε) X0 := by sorry
