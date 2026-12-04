-- Prove2me | Theorems.hex_7b.hex_b7.Thm_GlobalTheory_Glob_JetChainLin_jetC_eq
-- name    : GlobalTheory.Glob.JetChainLin.jetC_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:02:39.503157+00:00
-- url     : https://prove2.me/theorems/7bb753e5-5af2-5550-8cd9-5b3fdad4a0fb
-- title:
--   Jet Chain Lin: jet C eq
-- statement:
--   The Jet Chain Lin construction uses the jet C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JetCCompSubst.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JetCCompSubst.lean#L51-L54

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_89.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivAt0CompMem
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetCCompSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open scoped ContDiff
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.JetChainLin
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.Glob.JetChainLin.jetC_eq (cD : ι → ℂ) (G : VCx ι a b → ℂ) (hG : ∀ k : ℕ, ContDiff ℂ k G) (e : DVar ι a b →₀ ℕ) {n : ℕ}
    (f : Fin n → DVar ι a b) (hm : Finsupp.toMultiset e = (↑(List.ofFn f) : Multiset (DVar ι a b))) :
    jetC cD G e = (∏ i, cD (f i).1) * iteratedFDeriv ℂ n G 0 (fun i => coordX (f i)) := by sorry
