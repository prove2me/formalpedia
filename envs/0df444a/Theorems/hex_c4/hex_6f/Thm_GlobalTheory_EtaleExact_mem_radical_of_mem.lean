-- Prove2me | Theorems.hex_c4.hex_6f.Thm_GlobalTheory_EtaleExact_mem_radical_of_mem
-- name    : GlobalTheory.EtaleExact.mem_radical_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:55:06.340171+00:00
-- url     : https://prove2.me/theorems/c46ffdf9-110b-484e-9b9b-d88ad058a9f5
-- title:
--   Etale Exact: mem radical of mem
-- statement:
--   The Etale Exact construction uses the mem radical of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqTopOfSpanImage.lean#L80-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqTopOfSpanImage.lean#L80-L119

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtaleExact

theorem GlobalTheory.EtaleExact.mem_radical_of_mem {O E : Type} [CommRing O] [IsNoetherianRing O] [CommRing E] (p : ℕ)
    (hO : ∀ c : O, IsUnit c ∨ ∃ k : ℕ, (p : O) ∣ c ^ k)
    (ψ : PowerSeries O →+* E) (hX : IsUnit (ψ PowerSeries.X)) (m : Ideal E) (hm : m ≠ ⊤)
    (hp : (Ideal.span {(p : E)}).radical ≤ m) (f : PowerSeries O) (hf : ψ f ∈ m) :
    ψ f ∈ (Ideal.span {(p : E)}).radical := by sorry
