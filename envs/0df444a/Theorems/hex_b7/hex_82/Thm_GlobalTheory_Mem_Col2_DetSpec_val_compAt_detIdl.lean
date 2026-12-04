-- Prove2me | Theorems.hex_b7.hex_82.Thm_GlobalTheory_Mem_Col2_DetSpec_val_compAt_detIdl
-- name    : GlobalTheory.Mem.Col2.DetSpec.val_compAt_detIdl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:48:35.088341+00:00
-- url     : https://prove2.me/theorems/b782b590-9d93-5c85-8df1-1c742c242085
-- title:
--   Det Spec: val comp At det Idl
-- statement:
--   The Det Spec construction uses the val comp At det Idl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValDetSubOneLt.lean#L170-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValDetSubOneLt.lean#L170-L190

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF)
open GlobalTheory.CharValCompare (IsFr dt)
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DetSpec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] {n : ℕ}
  {hc : Formalism.BasicNotions.CMData F E}

theorem GlobalTheory.Mem.Col2.DetSpec.val_compAt_detIdl {SB : Finset (HeightOneSpectrum (𝓞 E))} (hSB : ∀ P ∈ SB, conjPrime₂ P ∉ SB)
    {N : Submodule (𝓞 E) (Sp E n)} (hN : IsSdLat N) {fr : HeightOneSpectrum (𝓞 E) → Sp E n ≃ₗ[E] Sp E n}
    (hf : ∀ P, IsFr P N (fr P)) (P : HeightOneSpectrum (𝓞 E)) :
    Valued.v (compAt P (detIdl SB N fr)) = P.valuation E (dt (fr P)) * Valued.v (compAt (conjPrime₂ P) (detIdl SB N fr)) := by sorry
